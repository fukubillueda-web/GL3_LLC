import GL3LLC.StationaryFieldFormalBridge
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped BigOperators PowerSeries LaurentSeries

namespace GL3LLC.StationaryFieldFormalEvaluation

open GL3LLC.CorrectionFieldJets
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.TruncatedCorrection
open GL3LLC.LaurentSupport
open GL3LLC.ResidualCharThree
open HahnSeries

/-! A finite Teichmuller jet determines the value of a local additive
character once the omitted tail lies in the conductor lattice. -/

theorem localAddChar_eval_of_finite_teich_jet
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (psi : LocalAddCharData K)
    (Psi : FiniteAddChar (ResidueField K))
    {ι : Type*} [Fintype ι]
    (s : ι → K) (D coeff : ι → ResidueField K)
    (hspec : ∀ i z,
      (Psi (D i * z) : ℂ) =
        (psi.character ((teichmuller K z : K) * s i) : ℂ))
    (y : K)
    (hcongr : y - ∑ i, (teichmuller K (coeff i) : K) * s i ∈
      lattice K (-psi.conductor)) :
    (psi.character y : ℂ) = (Psi (∑ i, D i * coeff i) : ℂ) := by
  classical
  let term : ι → K := fun i => (teichmuller K (coeff i) : K) * s i
  let rterm : ι → ResidueField K := fun i => D i * coeff i
  let S : K := ∑ i, term i
  have htriv : psi.character (y - S) = 1 := by
    apply psi.isConductor.trivial
    simpa [S, term] using hcongr
  have hy : y = (y - S) + S := by ring
  have hpsi_sum : ∀ t : Finset ι,
      (psi.character (∑ i ∈ t, term i) : ℂ) =
        ∏ i ∈ t, (psi.character (term i) : ℂ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha,
          ContinuousAddChar.map_add_eq_mul]
        simpa using
          congrArg (fun z : ℂ => (psi.character (term a) : ℂ) * z) ih
  have hPsi_sum : ∀ t : Finset ι,
      (Psi (∑ i ∈ t, rterm i) : ℂ) =
        ∏ i ∈ t, (Psi (rterm i) : ℂ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha,
          AddChar.map_add_eq_mul]
        simpa using congrArg (fun z : ℂ => (Psi (rterm a) : ℂ) * z) ih
  rw [hy, ContinuousAddChar.map_add_eq_mul, htriv, one_mul]
  change (psi.character S : ℂ) = (Psi (∑ i, rterm i) : ℂ)
  rw [show S = ∑ i ∈ Finset.univ, term i by simp [S],
    hpsi_sum Finset.univ,
    show (∑ i, rterm i) = ∑ i ∈ Finset.univ, rterm i by simp,
    hPsi_sum Finset.univ]
  apply Finset.prod_congr rfl
  intro i hi
  simpa [term, rterm] using (hspec i (coeff i)).symm

/-! The power-series truncation identity is valid for arbitrary power series,
not merely units. -/

theorem powerSeries_quotient_eq_trunc_general
    (k : Type*) [Field k] (N : ℕ) (hN : 0 < N)
    (v : PowerSeries k) :
    Ideal.Quotient.mk (truncationIdeal k N) v =
      Ideal.Quotient.mk (truncationIdeal k N)
        (PowerSeries.trunc N v : PowerSeries k) := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
  change v - (PowerSeries.trunc N v : PowerSeries k) ∈
    Ideal.span {(PowerSeries.X : PowerSeries k) ^ N}
  rw [Ideal.mem_span_singleton]
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro m hm
  rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm]
  simp

/-! Every integral element has finite Teichmuller/uniformizer coordinates
modulo the N-th maximal-ideal power. -/

theorem exists_ringPolynomial_congruent_to_integral
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hN : 0 < N) (hNe : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (z : ringOfIntegers K) :
    ∃ p : Polynomial (ResidueField K), p.natDegree < N ∧
      z - ringPolynomialOfPolynomial K N pi p ∈
        IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N := by
  let I := IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N
  let J := truncationIdeal (ResidueField K) N
  let T := truncatedDVREquiv K e he h3 N hN hNe pi hpi
  let q := T (Ideal.Quotient.mk I z)
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective q
  let p : Polynomial (ResidueField K) := PowerSeries.trunc N v
  have hp : p.natDegree < N := by
    cases N with
    | zero => omega
    | succ n =>
        dsimp [p]
        simpa using PowerSeries.natDegree_trunc_lt v n
  have hvp :
      Ideal.Quotient.mk J v =
        Ideal.Quotient.mk J (p : PowerSeries (ResidueField K)) := by
    simpa [J, p] using
      powerSeries_quotient_eq_trunc_general (ResidueField K) N hN v
  have hcoordz :
      T (Ideal.Quotient.mk I z) =
        Ideal.Quotient.mk J (p : PowerSeries (ResidueField K)) := by
    change q = _
    rw [← hv, hvp]
  have hcoordp :
      T (Ideal.Quotient.mk I
          (ringPolynomialOfPolynomial K N pi p)) =
        Ideal.Quotient.mk J (p : PowerSeries (ResidueField K)) := by
    simpa [I, J, T] using
      truncatedDVREquiv_ringPolynomialOfPolynomial
        K e he h3 N hN hNe pi hpi p hp
  have hmk :
      Ideal.Quotient.mk I z =
        Ideal.Quotient.mk I (ringPolynomialOfPolynomial K N pi p) := by
    apply T.injective
    exact hcoordz.trans hcoordp.symm
  refine ⟨p, hp, ?_⟩
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hmk

/-! A scaled version for points in a negative lattice.  This is the finite
    Teichmuller/uniformizer digit extraction used when the stationary phase
    representative has negative valuation.  The conclusion is deliberately a
    conductor-lattice remainder statement; it does not identify the selected
    field phase with a formal Laurent residue. -/

theorem exists_scaled_ringPolynomial_congruent
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (y : K)
    (hy : y ∈ lattice K (-((w + R : ℕ) : ℤ))) :
    ∃ p : Polynomial (ResidueField K), p.natDegree < R + 1 ∧
      y -
        (ringPolynomialOfPolynomial K (R + 1) pi p : K) /
          (pi : K) ^ (w + R) ∈
      lattice K (1 - (w : ℤ)) := by
  have hpiord : ord K (pi : K) = (1 : WithTop ℤ) := ord_uniformizer K hpi
  have hpi0 : (pi : K) ≠ 0 :=
    (ord_ne_top_iff K).1 (by rw [hpiord]; simp)
  have hpimem :
      (pi : K) ^ (w + R) ∈ lattice K ((w + R : ℕ) : ℤ) := by
    rw [mem_lattice, ord_pow, hpiord]
    simp
  have hzlat :
      y * (pi : K) ^ (w + R) ∈ lattice K 0 := by
    have hmul := mul_mem_lattice K hy hpimem
    have hdepth :
        -((w + R : ℕ) : ℤ) + ((w + R : ℕ) : ℤ) = 0 := by ring
    rw [hdepth] at hmul
    exact hmul
  let z : ringOfIntegers K :=
    ⟨y * (pi : K) ^ (w + R), (mem_lattice_zero_iff K).1 hzlat⟩
  obtain ⟨p, hp, hdiff⟩ :=
    exists_ringPolynomial_congruent_to_integral
      K e he h3 (R + 1) (by omega) hprec pi hpi z
  have hdiffLat :
      ((z : ringOfIntegers K) -
        ringPolynomialOfPolynomial K (R + 1) pi p : ringOfIntegers K) ∈
      IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (R + 1) := hdiff
  have hnum :
      ((z : ringOfIntegers K) : K) -
        (ringPolynomialOfPolynomial K (R + 1) pi p : K) ∈
      lattice K ((R + 1 : ℕ) : ℤ) := by
    exact (mem_maximalIdeal_pow_iff_mem_lattice K (R + 1)
      ((z : ringOfIntegers K) -
        ringPolynomialOfPolynomial K (R + 1) pi p)).1 hdiffLat
  have hinv :
      ((pi : K) ^ (w + R))⁻¹ ∈
        lattice K (-((w + R : ℕ) : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_pow, hpiord]
    simp
  have hquot :
      ((((z : ringOfIntegers K) : K) -
          (ringPolynomialOfPolynomial K (R + 1) pi p : K)) *
        ((pi : K) ^ (w + R))⁻¹) ∈
      lattice K (1 - (w : ℤ)) := by
    have hmul := mul_mem_lattice K hnum hinv
    have hdepth :
        ((R + 1 : ℕ) : ℤ) + (-((w + R : ℕ) : ℤ)) =
          1 - (w : ℤ) := by
      push_cast
      ring
    rw [hdepth] at hmul
    exact hmul
  refine ⟨p, hp, ?_⟩
  have hz : ((z : ringOfIntegers K) : K) =
      y * (pi : K) ^ (w + R) := rfl
  rw [hz] at hquot
  have hid :
      (y * (pi : K) ^ (w + R) -
          (ringPolynomialOfPolynomial K (R + 1) pi p : K)) *
          ((pi : K) ^ (w + R))⁻¹ =
        y -
          (ringPolynomialOfPolynomial K (R + 1) pi p : K) /
            (pi : K) ^ (w + R) := by
    field_simp [hpi0]
  rw [hid] at hquot
  exact hquot

theorem scaledRingPolynomial_eq_fin_sum
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (N M : ℕ) (pi : ringOfIntegers K)
    (p : Polynomial (ResidueField K)) :
    (ringPolynomialOfPolynomial K N pi p : K) / (pi : K) ^ M =
      ∑ i : Fin N,
        (teichmuller K (p.coeff i.1) : K) *
          ((pi : K) ^ i.1 / (pi : K) ^ M) := by
  unfold ringPolynomialOfPolynomial
  push_cast
  rw [Finset.sum_div]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_congr
  intro i
  ring

theorem localAddChar_eval_via_extension_jets
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (hcond : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (y : K)
    (hy : y ∈ lattice K (-((w + R : ℕ) : ℤ))) :
    ∃ p : Polynomial (ResidueField K), p.natDegree < R + 1 ∧
      (psi.character y : ℂ) =
        (Psi (∑ r : Fin (R + 1),
          extensionJetCoefficient K Psi hPsi psi
            e (w : ℤ) ((R - r.1 : ℕ) : ℤ) he h3 hcond
            (by
              have hr : r.1 ≤ R := by omega
              have hsub : R - r.1 + 1 ≤ R + 1 := by omega
              exact le_trans (by exact_mod_cast hsub) hprec)
            ((pi : K) ^ r.1 / (pi : K) ^ (w + R))
            (by
              have hr : r.1 ≤ R := by omega
              have hz :
                  (r.1 : ℤ) - ((w + R : ℕ) : ℤ) =
                    -((w : ℤ) + ((R - r.1 : ℕ) : ℤ)) := by
                push_cast
                omega
              rw [ord_div, ord_pow, ord_pow, ord_uniformizer K hpi]
              norm_num
              have hz' := congrArg (fun z : ℤ => (z : WithTop ℤ)) hz
              simpa [neg_add, add_comm] using hz')
            * p.coeff r.1) : ℂ) := by
  obtain ⟨p, hp, hpcongr⟩ :=
    exists_scaled_ringPolynomial_congruent
      K (3 * e) (by omega) h3 w R
        (by omega) pi hpi y hy
  let depth : Fin (R + 1) → ℕ := fun r => R - r.1
  let s : Fin (R + 1) → K :=
    fun r => (pi : K) ^ r.1 / (pi : K) ^ (w + R)
  have hi : ∀ r : Fin (R + 1), ((depth r : ℕ) : ℤ) + 1 ≤ e := by
    intro r
    have hr : r.1 ≤ R := by omega
    have hsub : depth r + 1 ≤ R + 1 := by
      dsimp [depth]
      omega
    exact le_trans (by exact_mod_cast hsub) hprec
  have hs : ∀ r : Fin (R + 1),
      ord K (s r) =
        ((-((w : ℤ) + (depth r : ℕ)) : ℤ) : WithTop ℤ) := by
    intro r
    dsimp [s, depth]
    have hr : r.1 ≤ R := by omega
    have hz :
        (r.1 : ℤ) - ((w + R : ℕ) : ℤ) =
          -((w : ℤ) + ((R - r.1 : ℕ) : ℤ)) := by
      push_cast
      omega
    rw [ord_div, ord_pow, ord_pow, ord_uniformizer K hpi]
    norm_num
    have hz' := congrArg (fun z : ℤ => (z : WithTop ℤ)) hz
    simpa [neg_add, add_comm] using hz'
  let D : Fin (R + 1) → ResidueField K := fun r =>
    extensionJetCoefficient K Psi hPsi psi
      e (w : ℤ) (depth r : ℤ) he h3 hcond
      (hi r) (s r) (hs r)
  have hspec : ∀ r : Fin (R + 1), ∀ z : ResidueField K,
      (Psi (D r * z) : ℂ) =
        (psi.character ((teichmuller K z : K) * s r) : ℂ) := by
    intro r z
    exact extensionJetCoefficient_spec K Psi hPsi psi
      e (w : ℤ) (depth r : ℤ) he h3 hcond
      (hi r) (s r) (hs r) z
  have hsum :
      ∑ r : Fin (R + 1),
          (teichmuller K (p.coeff r.1) : K) * s r =
        (ringPolynomialOfPolynomial K (R + 1) pi p : K) /
          (pi : K) ^ (w + R) := by
    simpa [s] using
      (scaledRingPolynomial_eq_fin_sum
        K (R + 1) (w + R) pi p).symm
  have hcongr :
      y - ∑ r : Fin (R + 1),
          (teichmuller K (p.coeff r.1) : K) * s r ∈
        lattice K (-psi.conductor) := by
    rw [hsum, hcond]
    simpa only [neg_sub] using hpcongr
  have hval := localAddChar_eval_of_finite_teich_jet
    K psi Psi s D (fun r => p.coeff r.1) hspec y hcongr
  refine ⟨p, hp, ?_⟩
  simpa [D, depth, s] using hval

noncomputable def negativeFiniteJet {k : Type*} [Field k]
    (w : ℤ) (R : ℕ) (a : Fin (R + 1) → k) : k⸨X⸩ :=
  ∑ i : Fin (R + 1),
    HahnSeries.single (-(w + (i.1 : ℤ))) (a i)

theorem shiftedFiniteJet_eq_sum_shifted
    {k : Type*} [Field k]
    (w : ℤ) (R : ℕ) (D : Fin (R + 1) → k) :
    GL3LLC.CorrectionCharacter.shiftedFiniteJet w R D =
      ∑ i : Fin (R + 1),
        HahnSeries.single (w + (i.1 : ℤ)) (D i) := by
  unfold GL3LLC.CorrectionCharacter.shiftedFiniteJet
  unfold GL3LLC.CorrectionCharacter.finiteJet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [HahnSeries.single_mul_single]
  simp

theorem negativeFiniteJet_coeff_matching
    {k : Type*} [Field k]
    (w : ℤ) (R : ℕ) (a : Fin (R + 1) → k)
    (i : Fin (R + 1)) :
    (negativeFiniteJet w R a).coeff (-(w + (i.1 : ℤ))) = a i := by
  classical
  simp only [negativeFiniteJet, HahnSeries.coeff_sum,
    HahnSeries.coeff_single]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    split_ifs with hEq
    · exfalso
      apply hji
      apply Fin.ext
      omega
    · rfl
  · simp

theorem logResidue_shifted_mul_negativeFiniteJet
    {k : Type*} [Field k]
    (w : ℤ) (R : ℕ)
    (D a : Fin (R + 1) → k) :
    logResidue
        (GL3LLC.CorrectionCharacter.shiftedFiniteJet w R D *
          negativeFiniteJet w R a) =
      ∑ i : Fin (R + 1), D i * a i := by
  rw [shiftedFiniteJet_eq_sum_shifted]
  rw [Finset.sum_mul]
  simp only [logResidue, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [HahnSeries.coeff_single_mul]
  have hcoeff := negativeFiniteJet_coeff_matching w R a i
  simpa using congrArg (fun z => D i * z) hcoeff

/-! Finite duality needs only the model character values of the proposed
coordinate Q, not a second exact trace identity. -/

theorem selected_qc_class_of_trace_and_model_evaluation
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    (psiF : LocalAddCharData F) (psiE : LocalAddCharData E)
    (htrace : psiE.character = psiF.character.compTrace)
    (w d j : ℤ) (hcond : psiE.conductor = w - 1)
    (hjd : j ≤ d + 1) (q_c Q : E) (c : F) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E j → x ∈ X)
    (hcertificate_c : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hQeval : ∀ x : E, x ∈ lattice E j →
      psiE.character (Q * x) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈ lattice E ((1 - w) - (d + 1)))
    (hQ_mem : Q ∈ lattice E ((1 - w) - (d + 1))) :
    latticeQuotientMk E (sub_le_sub_left hjd (1 - w))
        ⟨q_c, hqc_mem⟩ =
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w))
        ⟨Q, hQ_mem⟩ := by
  have hqc_eval :=
    StationaryFieldFormalBridge.qc_character_evaluation_of_trace_certificate
      F E psiF psiE htrace q_c c X hcertificate_c
  exact
    GL3LLC.StrictStationaryLaurentCoordinates.qc_to_Q_finite_duality_class
      E psiE w d j hcond hjd q_c Q
      (fun x hx => (hqc_eval x (hX x hx)).trans (hQeval x hx).symm)
      hqc_mem hQ_mem

theorem trace_and_model_evaluation_imply_negative_quadratic_phase
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    (psiF : LocalAddCharData F) (psiE : LocalAddCharData E)
    (htrace : psiE.character = psiF.character.compTrace)
    (w d S j : ℤ) (hcond : psiE.conductor = w - 1)
    (hjd : j ≤ d + 1) (q_c Q xnu : E) (c : F) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E j → x ∈ X)
    (hcertificate_c : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hQeval : ∀ x : E, x ∈ lattice E j →
      psiE.character (Q * x) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈ lattice E ((1 - w) - (d + 1)))
    (hQ_mem : Q ∈ lattice E ((1 - w) - (d + 1)))
    (hxnu : ord E xnu = ((-S : ℤ) : WithTop ℤ))
    (h2 : ord E (2 : E) = (0 : WithTop ℤ))
    (hj : j ≤ S - w - d) :
    psiE.character (-(Q ^ 2 / ((2 : E) * xnu))) =
      psiE.character (-(q_c ^ 2 / ((2 : E) * xnu))) := by
  have hclass :=
    selected_qc_class_of_trace_and_model_evaluation
      F E psiF psiE htrace w d j hcond hjd q_c Q c X hX
        hcertificate_c hQeval hqc_mem hQ_mem
  exact
    GL3LLC.StationaryQuadraticPhaseBridge.quotient_class_eq_implies_negative_quadratic_phase
      E psiE w d S j hcond hjd q_c Q xnu
      hqc_mem hQ_mem hclass hxnu h2 hj

/-! Scaling a Laurent series by X^M and taking its nonnegative part
turns equality in the truncated DVR coordinate into equality of the relevant
negative Laurent coefficients. -/

noncomputable def scaledLaurentPowerSeries
    {k : Type*} [Field k] (M : ℕ) (Y : k⸨X⸩) : k⟦X⟧ :=
  nonnegativePart (HahnSeries.single (M : ℤ) 1 * Y)

theorem coeff_scaledLaurentPowerSeries
    {k : Type*} [Field k] (M n : ℕ) (Y : k⸨X⸩) :
    PowerSeries.coeff n (scaledLaurentPowerSeries M Y) =
      Y.coeff ((n : ℤ) - M) := by
  simp [scaledLaurentPowerSeries, nonnegativePart,
    HahnSeries.coeff_single_mul]

theorem powerSeries_coeff_eq_of_quotient_eq
    {k : Type*} [Field k] (N : ℕ)
    (v u : k⟦X⟧)
    (hquot :
      Ideal.Quotient.mk (truncationIdeal k N) v =
        Ideal.Quotient.mk (truncationIdeal k N) u)
    {n : ℕ} (hn : n < N) :
    PowerSeries.coeff n v = PowerSeries.coeff n u := by
  have hmem :
      v - u ∈ truncationIdeal k N :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hquot
  change v - u ∈ Ideal.span {(PowerSeries.X : k⟦X⟧) ^ N} at hmem
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hmem
  have hz := hmem n hn
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

theorem formal_negative_coefficients_of_scaled_quotient
    {k : Type*} [Field k]
    (w R : ℕ) (Y : k⸨X⸩) (p : Polynomial k)
    (hquot :
      Ideal.Quotient.mk (truncationIdeal k (R + 1))
          (scaledLaurentPowerSeries (w + R) Y) =
        Ideal.Quotient.mk (truncationIdeal k (R + 1))
          (p : PowerSeries k)) :
    ∀ i : Fin (R + 1),
      Y.coeff (-((w : ℤ) + (i.1 : ℤ))) =
        p.coeff (R - i.1) := by
  intro i
  let n : ℕ := R - i.1
  have hn : n < R + 1 := by
    dsimp [n]
    omega
  have hc := powerSeries_coeff_eq_of_quotient_eq
    (R + 1) (scaledLaurentPowerSeries (w + R) Y)
      (p : PowerSeries k) hquot hn
  rw [coeff_scaledLaurentPowerSeries] at hc
  have hexp :
      ((n : ℤ) - ((w + R : ℕ) : ℤ)) =
        -((w : ℤ) + (i.1 : ℤ)) := by
    dsimp [n]
    push_cast
    omega
  rw [hexp] at hc
  simpa using hc

theorem logResidue_shiftedFiniteJet_mul
    {k : Type*} [Field k]
    (w : ℤ) (R : ℕ)
    (D : Fin (R + 1) → k) (Y : k⸨X⸩) :
    logResidue
        (GL3LLC.CorrectionCharacter.shiftedFiniteJet w R D * Y) =
      ∑ i : Fin (R + 1),
        D i * Y.coeff (-(w + (i.1 : ℤ))) := by
  rw [shiftedFiniteJet_eq_sum_shifted]
  rw [Finset.sum_mul]
  simp only [logResidue, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [HahnSeries.coeff_single_mul]
  congr 1
  simp

theorem reverse_depth_sum_rev
    {k : Type*} [CommRing k] (R : ℕ)
    (D a : Fin (R + 1) → k) :
    (∑ r : Fin (R + 1), D r.rev * a r) =
      ∑ i : Fin (R + 1), D i * a i.rev := by
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro r
  simp

theorem logResidue_eq_reverse_digit_sum_of_scaled_quotient
    {k : Type*} [Field k]
    (w R : ℕ) (D : Fin (R + 1) → k)
    (Y : k⸨X⸩) (p : Polynomial k)
    (hquot :
      Ideal.Quotient.mk (truncationIdeal k (R + 1))
          (scaledLaurentPowerSeries (w + R) Y) =
        Ideal.Quotient.mk (truncationIdeal k (R + 1))
          (p : PowerSeries k)) :
    logResidue
        (GL3LLC.CorrectionCharacter.shiftedFiniteJet (w : ℤ) R D * Y) =
      ∑ r : Fin (R + 1), D r.rev * p.coeff r.1 := by
  rw [logResidue_shiftedFiniteJet_mul]
  calc
    (∑ i : Fin (R + 1),
        D i * Y.coeff (-((w : ℤ) + (i.1 : ℤ)))) =
      ∑ i : Fin (R + 1), D i * p.coeff (R - i.1) := by
        apply Fintype.sum_congr
        intro i
        rw [formal_negative_coefficients_of_scaled_quotient w R Y p hquot i]
    _ = ∑ r : Fin (R + 1), D r.rev * p.coeff r.1 := by
      simpa [Fin.val_rev] using
        (reverse_depth_sum_rev R D (fun r => p.coeff r.1)).symm


theorem localAddChar_eval_via_extension_jets_of_congruent
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (hcond : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (y : K) (p : Polynomial (ResidueField K))
    (hcongr :
      y - (ringPolynomialOfPolynomial K (R + 1) pi p : K) /
          (pi : K) ^ (w + R) ∈ lattice K (1 - (w : ℤ))) :
    (psi.character y : ℂ) =
      (Psi (∑ r : Fin (R + 1),
        extensionJetCoefficient K Psi hPsi psi
          e (w : ℤ) ((R - r.1 : ℕ) : ℤ) he h3 hcond
          (by
            have hr : r.1 ≤ R := by omega
            have hsub : R - r.1 + 1 ≤ R + 1 := by omega
            exact le_trans (by exact_mod_cast hsub) hprec)
          ((pi : K) ^ r.1 / (pi : K) ^ (w + R))
          (by
            have hr : r.1 ≤ R := by omega
            have hz :
                (r.1 : ℤ) - ((w + R : ℕ) : ℤ) =
                  -((w : ℤ) + ((R - r.1 : ℕ) : ℤ)) := by
              push_cast
              omega
            rw [ord_div, ord_pow, ord_pow, ord_uniformizer K hpi]
            norm_num
            have hz' := congrArg (fun z : ℤ => (z : WithTop ℤ)) hz
            simpa [neg_add, add_comm] using hz')
          * p.coeff r.1) : ℂ) := by
  let depth : Fin (R + 1) → ℕ := fun r => R - r.1
  let s : Fin (R + 1) → K :=
    fun r => (pi : K) ^ r.1 / (pi : K) ^ (w + R)
  have hi : ∀ r : Fin (R + 1), ((depth r : ℕ) : ℤ) + 1 ≤ e := by
    intro r
    have hr : r.1 ≤ R := by omega
    have hsub : depth r + 1 ≤ R + 1 := by
      dsimp [depth]
      omega
    exact le_trans (by exact_mod_cast hsub) hprec
  have hs : ∀ r : Fin (R + 1),
      ord K (s r) =
        ((-((w : ℤ) + (depth r : ℕ)) : ℤ) : WithTop ℤ) := by
    intro r
    dsimp [s, depth]
    have hr : r.1 ≤ R := by omega
    have hz :
        (r.1 : ℤ) - ((w + R : ℕ) : ℤ) =
          -((w : ℤ) + ((R - r.1 : ℕ) : ℤ)) := by
      push_cast
      omega
    rw [ord_div, ord_pow, ord_pow, ord_uniformizer K hpi]
    norm_num
    have hz' := congrArg (fun z : ℤ => (z : WithTop ℤ)) hz
    simpa [neg_add, add_comm] using hz'
  let D : Fin (R + 1) → ResidueField K := fun r =>
    extensionJetCoefficient K Psi hPsi psi
      e (w : ℤ) (depth r : ℤ) he h3 hcond
      (hi r) (s r) (hs r)
  have hspec : ∀ r : Fin (R + 1), ∀ z : ResidueField K,
      (Psi (D r * z) : ℂ) =
        (psi.character ((teichmuller K z : K) * s r) : ℂ) := by
    intro r z
    exact extensionJetCoefficient_spec K Psi hPsi psi
      e (w : ℤ) (depth r : ℤ) he h3 hcond
      (hi r) (s r) (hs r) z
  have hsum :
      ∑ r : Fin (R + 1),
          (teichmuller K (p.coeff r.1) : K) * s r =
        (ringPolynomialOfPolynomial K (R + 1) pi p : K) /
          (pi : K) ^ (w + R) := by
    simpa [s] using
      (scaledRingPolynomial_eq_fin_sum
        K (R + 1) (w + R) pi p).symm
  have htail :
      y - ∑ r : Fin (R + 1),
          (teichmuller K (p.coeff r.1) : K) * s r ∈
        lattice K (-psi.conductor) := by
    rw [hsum, hcond]
    simpa only [neg_sub] using hcongr
  have hval := localAddChar_eval_of_finite_teich_jet
    K psi Psi s D (fun r => p.coeff r.1) hspec y htail
  simpa [D, depth, s] using hval

noncomputable def canonicalExtensionJet
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (hcond : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    Fin (R + 1) → ResidueField K := fun i =>
  extensionJetCoefficient K Psi hPsi psi
    e (w : ℤ) (i.1 : ℤ) he h3 hcond
    (by
      have hi : i.1 + 1 ≤ R + 1 := by omega
      exact le_trans (by exact_mod_cast hi) hprec)
    ((pi : K) ^ (R - i.1) / (pi : K) ^ (w + R))
    (by
      have hi : i.1 ≤ R := by omega
      have hz :
          ((R - i.1 : Nat) : ℤ) - ((w + R : ℕ) : ℤ) =
            -((w : ℤ) + (i.1 : ℤ)) := by
        push_cast
        omega
      rw [ord_div, ord_pow, ord_pow, ord_uniformizer K hpi]
      norm_num
      have hz' := congrArg (fun z : ℤ => (z : WithTop ℤ)) hz
      simpa [neg_add, add_comm] using hz')

theorem canonicalExtensionJet_eq_of_evaluation
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (hcond : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Dc : Fin (R + 1) → ResidueField K)
    (hDc : ∀ i : Fin (R + 1), ∀ z : ResidueField K,
      (Psi (Dc i * z) : ℂ) =
        (psi.character
          ((teichmuller K z : K) *
            ((pi : K) ^ (R - i.1) / (pi : K) ^ (w + R))) : ℂ)) :
    canonicalExtensionJet K e he h3 w R hprec Psi hPsi psi hcond pi hpi = Dc := by
  funext i
  unfold canonicalExtensionJet
  apply extensionJetCoefficient_eq_of_evaluation
    K Psi hPsi psi e (w : ℤ) (i.1 : ℤ) he h3 hcond
  intro z
  exact hDc i z

theorem localAddChar_eq_logResidue_of_common_polynomial
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (hcond : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (y : K) (p : Polynomial (ResidueField K))
    (hcongr :
      y - (ringPolynomialOfPolynomial K (R + 1) pi p : K) /
          (pi : K) ^ (w + R) ∈ lattice K (1 - (w : ℤ)))
    (Y : (ResidueField K)⸨X⸩)
    (hquot :
      Ideal.Quotient.mk (truncationIdeal (ResidueField K) (R + 1))
          (scaledLaurentPowerSeries (w + R) Y) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField K) (R + 1))
          (p : PowerSeries (ResidueField K))) :
    (psi.character y : ℂ) =
      (Psi (logResidue
        (GL3LLC.CorrectionCharacter.shiftedFiniteJet (w : ℤ) R
          (canonicalExtensionJet K e he h3 w R hprec Psi hPsi psi hcond pi hpi) *
          Y)) : ℂ) := by
  have hfield := localAddChar_eval_via_extension_jets_of_congruent
    K e he h3 w R hprec Psi hPsi psi hcond pi hpi y p hcongr
  let D := canonicalExtensionJet K e he h3 w R hprec Psi hPsi psi hcond pi hpi
  have hformal := logResidue_eq_reverse_digit_sum_of_scaled_quotient
    w R D Y p hquot
  have hsum :
      (∑ r : Fin (R + 1),
        extensionJetCoefficient K Psi hPsi psi
          e (w : ℤ) ((R - r.1 : ℕ) : ℤ) he h3 hcond
          (by
            have hr : r.1 ≤ R := by omega
            have hsub : R - r.1 + 1 ≤ R + 1 := by omega
            exact le_trans (by exact_mod_cast hsub) hprec)
          ((pi : K) ^ r.1 / (pi : K) ^ (w + R))
          (by
            have hr : r.1 ≤ R := by omega
            have hz :
                (r.1 : ℤ) - ((w + R : ℕ) : ℤ) =
                  -((w : ℤ) + ((R - r.1 : ℕ) : ℤ)) := by
              push_cast
              omega
            rw [ord_div, ord_pow, ord_pow, ord_uniformizer K hpi]
            norm_num
            have hz' := congrArg (fun z : ℤ => (z : WithTop ℤ)) hz
            simpa [neg_add, add_comm] using hz')
          * p.coeff r.1) =
        ∑ r : Fin (R + 1), D r.rev * p.coeff r.1 := by
    apply Fintype.sum_congr
    intro r
    dsimp [D, canonicalExtensionJet]
    congr 2
    · simp
    · congr 2
      omega
  calc
    (psi.character y : ℂ) =
        (Psi (∑ r : Fin (R + 1),
          extensionJetCoefficient K Psi hPsi psi
            e (w : ℤ) ((R - r.1 : ℕ) : ℤ) he h3 hcond
            (by
              have hr : r.1 ≤ R := by omega
              have hsub : R - r.1 + 1 ≤ R + 1 := by omega
              exact le_trans (by exact_mod_cast hsub) hprec)
            ((pi : K) ^ r.1 / (pi : K) ^ (w + R))
            (by
              have hr : r.1 ≤ R := by omega
              have hz :
                  (r.1 : ℤ) - ((w + R : ℕ) : ℤ) =
                    -((w : ℤ) + ((R - r.1 : ℕ) : ℤ)) := by
                push_cast
                omega
              rw [ord_div, ord_pow, ord_pow, ord_uniformizer K hpi]
              norm_num
              have hz' := congrArg (fun z : ℤ => (z : WithTop ℤ)) hz
              simpa [neg_add, add_comm] using hz')
            * p.coeff r.1) : ℂ) := hfield
    _ = (Psi (∑ r : Fin (R + 1), D r.rev * p.coeff r.1) : ℂ) := by
      rw [hsum]
    _ = (Psi (logResidue
        (GL3LLC.CorrectionCharacter.shiftedFiniteJet (w : ℤ) R D * Y)) : ℂ) := by
      rw [hformal]
    _ = _ := rfl


set_option maxHeartbeats 2000000 in
theorem localAddChar_eq_logResidue_of_formal_truncation
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (hcond : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (y : K)
    (Y : (ResidueField K)⸨X⸩)
    (hcongr :
      y -
        (ringPolynomialOfPolynomial K (R + 1) pi
          (PowerSeries.trunc (R + 1)
            (scaledLaurentPowerSeries (w + R) Y)) : K) /
          (pi : K) ^ (w + R) ∈
        lattice K (1 - (w : ℤ))) :
    (psi.character y : ℂ) =
      (Psi (logResidue
        (GL3LLC.CorrectionCharacter.shiftedFiniteJet (w : ℤ) R
          (canonicalExtensionJet K e he h3 w R hprec Psi hPsi psi hcond pi hpi) *
          Y)) : ℂ) := by
  let v : PowerSeries (ResidueField K) :=
    scaledLaurentPowerSeries (w + R) Y
  let p : Polynomial (ResidueField K) := PowerSeries.trunc (R + 1) v
  have hquot :
      Ideal.Quotient.mk (truncationIdeal (ResidueField K) (R + 1)) v =
        Ideal.Quotient.mk (truncationIdeal (ResidueField K) (R + 1))
          (p : PowerSeries (ResidueField K)) := by
    exact powerSeries_quotient_eq_trunc_general
      (ResidueField K) (R + 1) (by omega) v
  exact localAddChar_eq_logResidue_of_common_polynomial
    K e he h3 w R hprec Psi hPsi psi hcond pi hpi y p
      (by simpa [p, v] using hcongr) Y
      (by simpa [p, v] using hquot)


theorem absoluteTrace_logResidue_cubic_model
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (D Q C A c W X : k⸨X⸩)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 = c)
    (hA : A ^ 3 = W) :
    absoluteTraceAddCharThree k psi0
        (logResidue (D * Q * X)) =
      absoluteTraceAddCharThree k psi0
        (logResidue (c * W * X ^ 3)) := by
  have hcube :
      (D * Q * X) ^ 3 = c * W * X ^ 3 := by
    calc
      (D * Q * X) ^ 3 = (D * Q) ^ 3 * X ^ 3 := by rw [mul_pow]
      _ = (C * A) ^ 3 * X ^ 3 := by rw [hDQ]
      _ = c * W * X ^ 3 := by rw [mul_pow, hC, hA]
  have hcoeff :
      (logResidue (D * Q * X)) ^ 3 =
        logResidue ((D * Q * X) ^ 3) := by
    symm
    exact GL3LLC.LaurentSupport.coeff_zero_cube (D * Q * X)
  calc
    absoluteTraceAddCharThree k psi0
        (logResidue (D * Q * X)) =
      absoluteTraceAddCharThree k psi0
        ((logResidue (D * Q * X)) ^ 3) := by
          symm
          exact absoluteTraceAddCharThree_cube k psi0 _
    _ = absoluteTraceAddCharThree k psi0
        (logResidue ((D * Q * X) ^ 3)) := by rw [hcoeff]
    _ = absoluteTraceAddCharThree k psi0
        (logResidue (c * W * X ^ 3)) := by rw [hcube]

theorem exists_cform_coordinate
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (R d : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K))
    (c : K) (hc : ord K c = ((-(d : ℤ)) : WithTop ℤ)) :
    ∃ p : Polynomial (ResidueField K), p.natDegree < R + 1 ∧
      c - (ringPolynomialOfPolynomial K (R + 1) rho p : K) /
          (rho : K) ^ d ∈
        lattice K (((R + 1 : ℕ) : ℤ) - (d : ℤ)) := by
  have hrhoord : ord K (rho : K) = (1 : WithTop ℤ) := ord_uniformizer K hrho
  have hrho0 : (rho : K) ≠ 0 :=
    (ord_ne_top_iff K).1 (by rw [hrhoord]; simp)
  have hzord :
      ord K (c * (rho : K) ^ d) = (0 : WithTop ℤ) := by
    rw [ord_mul, hc, ord_pow, hrhoord]
    norm_num
  have hzmem : c * (rho : K) ^ d ∈ lattice K 0 := by
    rw [mem_lattice, hzord]
    simp
  let z : ringOfIntegers K :=
    ⟨c * (rho : K) ^ d, (mem_lattice_zero_iff K).1 hzmem⟩
  obtain ⟨p, hp, hdiff⟩ :=
    exists_ringPolynomial_congruent_to_integral
      K e he h3 (R + 1) (by omega) hprec rho hrho z
  have hnum :
      ((z : ringOfIntegers K) : K) -
          (ringPolynomialOfPolynomial K (R + 1) rho p : K) ∈
        lattice K ((R + 1 : ℕ) : ℤ) := by
    exact (mem_maximalIdeal_pow_iff_mem_lattice K (R + 1)
      (z - ringPolynomialOfPolynomial K (R + 1) rho p)).1 hdiff
  have hinv :
      ((rho : K) ^ d)⁻¹ ∈ lattice K (-(d : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_pow, hrhoord]
    simp
  have hmul := mul_mem_lattice K hnum hinv
  have hdepth :
      ((R + 1 : ℕ) : ℤ) + (-(d : ℤ)) =
        ((R + 1 : ℕ) : ℤ) - (d : ℤ) := by ring
  rw [hdepth] at hmul
  refine ⟨p, hp, ?_⟩
  have hz : ((z : ringOfIntegers K) : K) = c * (rho : K) ^ d := rfl
  rw [hz] at hmul
  have hid :
      (c * (rho : K) ^ d -
          (ringPolynomialOfPolynomial K (R + 1) rho p : K)) *
          ((rho : K) ^ d)⁻¹ =
        c - (ringPolynomialOfPolynomial K (R + 1) rho p : K) /
          (rho : K) ^ d := by
    field_simp [hrho0]
  rw [hid] at hmul
  exact hmul

theorem cform_remainder_invisible_on_stationary_monomial
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (R d j l : ℕ) (hR : d - j ≤ R) (hjl : j ≤ l)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K))
    (err : K)
    (herr : err ∈ lattice K (((R + 1 : ℕ) : ℤ) - (d : ℤ)))
    (z : ResidueField K) :
    err * (teichmuller K z : K) ^ 3 * (rho : K) ^ l ∈ lattice K 1 := by
  have ht : (teichmuller K z : K) ∈ lattice K 0 := by
    exact (mem_lattice_zero_iff K).2 (teichmuller K z).property
  have ht2 : (teichmuller K z : K) ^ 2 ∈ lattice K 0 := by
    simpa [pow_two] using mul_mem_lattice K ht ht
  have ht3 : (teichmuller K z : K) ^ 3 ∈ lattice K 0 := by
    simpa [pow_succ] using mul_mem_lattice K ht2 ht
  have hrhoPow :
      (rho : K) ^ l ∈ lattice K (l : ℤ) := by
    rw [mem_lattice, ord_pow, ord_uniformizer K hrho]
    simp
  have h1 := mul_mem_lattice K herr ht3
  have h2 := mul_mem_lattice K h1 hrhoPow
  have hdepth :
      (1 : ℤ) ≤ (((R + 1 : ℕ) : ℤ) - (d : ℤ)) + (l : ℤ) := by
    by_cases hdj : d ≤ j
    · omega
    · have hdj' : j < d := Nat.lt_of_not_ge hdj
      have hR' : d - j ≤ R := hR
      omega
  exact lattice_antitone K hdepth (by
    simpa [add_assoc] using h2)

theorem exact_monomial_norm
    (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3)
    (t : F) (u pi : E) (l : ℤ)
    (htu : algebraMap F E t = u) :
    Algebra.norm F (u * pi ^ l) =
      t ^ 3 * (Algebra.norm F pi) ^ l := by
  rw [← htu]
  rw [map_mul]
  rw [Algebra.norm_zpow (K := F) pi l]
  rw [Algebra.norm_algebraMap, hdeg]

end GL3LLC.StationaryFieldFormalEvaluation
