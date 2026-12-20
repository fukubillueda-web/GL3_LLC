import GL3LLC.StationaryMonomialEvaluation
import GL3LLC.StationarySelectedQEvaluation
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries

namespace GL3LLC.StationaryFieldFormalEvaluation

open GL3LLC.CorrectionCharacter
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.StrictKappaTransportCompatibility

set_option maxHeartbeats 3000000

theorem stationary_ringPolynomial_prefix_remainder_mem
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (N L : Nat) (hNL : N ≤ L)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (p : Polynomial (ResidueField K)) :
    (ringPolynomialOfPolynomial K L pi p : K) -
        (ringPolynomialOfPolynomial K N pi p : K) ∈
      lattice K (N : Int) := by
  induction L with
  | zero =>
      have hN0 : N = 0 := by omega
      subst N
      simp [ringPolynomialOfPolynomial, mem_lattice]
  | succ L ih =>
      by_cases hEq : N = L + 1
      · subst N
        simp
      · have hNL' : N ≤ L := by omega
        have hprev := ih hNL'
        have hteich :
            (teichmuller K (p.coeff L) : K) ∈ lattice K 0 :=
          (mem_lattice_zero_iff K).2 (teichmuller K (p.coeff L)).property
        have hpipow :
            (pi : K) ^ L ∈ lattice K (L : Int) := by
          rw [mem_lattice, ord_pow, ord_uniformizer K hpi]
          simp
        have htermL :
            (teichmuller K (p.coeff L) : K) * (pi : K) ^ L ∈
              lattice K (L : Int) := by
          simpa using mul_mem_lattice K hteich hpipow
        have htermN :
            (teichmuller K (p.coeff L) : K) * (pi : K) ^ L ∈
              lattice K (N : Int) :=
          lattice_antitone K (by exact_mod_cast hNL') htermL
        have hadd := add_mem_lattice K hprev htermN
        unfold ringPolynomialOfPolynomial at hadd ⊢
        rw [Finset.sum_range_succ]
        push_cast at hadd ⊢
        convert hadd using 1 <;> ring

theorem stationary_scaled_ringPolynomial_prefix_remainder_mem
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (N L d : Nat) (hNL : N ≤ L)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (p : Polynomial (ResidueField K)) :
    (ringPolynomialOfPolynomial K L pi p : K) / (pi : K) ^ d -
        (ringPolynomialOfPolynomial K N pi p : K) / (pi : K) ^ d ∈
      lattice K ((N : Int) - d) := by
  have hnum :=
    stationary_ringPolynomial_prefix_remainder_mem K N L hNL pi hpi p
  have hinv :
      ((pi : K) ^ d)⁻¹ ∈ lattice K (-(d : Int)) := by
    rw [mem_lattice, ord_inv, ord_pow, ord_uniformizer K hpi]
    simp
  have hmul := mul_mem_lattice K hnum hinv
  rw [show (N : Int) + (-(d : Int)) = (N : Int) - d by ring] at hmul
  convert hmul using 1 <;> ring

theorem finiteJet_coeff_nat_of_lt
    {k : Type*} [Field k]
    (R n : Nat) (hn : n < R + 1) (a : Fin (R + 1) → k) :
    (finiteJet R a).coeff (n : Int) = a ⟨n, hn⟩ := by
  classical
  simp only [finiteJet, HahnSeries.coeff_sum, HahnSeries.coeff_single]
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro b hb hbn
    have hbval : b.1 ≠ n := by
      intro h
      apply hbn
      exact Fin.ext h
    have hbcast : (n : Int) ≠ (b.1 : Int) := by exact_mod_cast hbval.symm
    simp [hbcast]
  · simp

theorem scaledLaurentPowerSeries_shiftedFiniteJet_coeff
    {k : Type*} [Field k]
    (d R n : Nat) (hn : n < R + 1) (a : Fin (R + 1) → k) :
    PowerSeries.coeff n
        (scaledLaurentPowerSeries d
          (shiftedFiniteJet (-(d : Int)) R a)) =
      a ⟨n, hn⟩ := by
  rw [coeff_scaledLaurentPowerSeries]
  simp only [shiftedFiniteJet, HahnSeries.coeff_single_mul]
  convert finiteJet_coeff_nat_of_lt R n hn a using 2 <;> push_cast <;> ring

theorem ringPolynomialOfPolynomial_trunc_eq_prefix
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (N L : Nat) (hNL : N ≤ L)
    (pi : ringOfIntegers K) (p : Polynomial (ResidueField K)) :
    ringPolynomialOfPolynomial K L pi
        (PowerSeries.trunc N (p : PowerSeries (ResidueField K))) =
      ringPolynomialOfPolynomial K N pi p := by
  classical
  unfold ringPolynomialOfPolynomial
  rw [← Finset.sum_subset (Finset.range_mono hNL)]
  · apply Finset.sum_congr rfl
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    simp [PowerSeries.coeff_trunc, hiN]
  · intro i hiL hiN
    have hNi : N ≤ i := Nat.le_of_not_gt (by simpa using hiN)
    simp [PowerSeries.coeff_trunc, hNi.not_gt]

/-- The actual base-field coefficient has a finite Laurent coordinate whose
selected field realization agrees with it through stationary depth `1-j`. -/
theorem exists_selectedCFieldAtRadius_coordinate
    (F : Type*) [Field F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (e : Int) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop Int))
    (d j R : Nat) (hjd : j ≤ d) (hR : d - j ≤ R)
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (hc : ord F c = ((-(d : Int)) : WithTop Int)) :
    ∃ c0 : (ResidueField F)⸨X⸩,
      c0.order = -((d : Nat) : Int) ∧
      c - selectedCFieldAtRadius F d j R rho c0 ∈
        lattice F (1 - (j : Int)) := by
  obtain ⟨p, hp, hfull⟩ :=
    exists_cform_coordinate F e he h3F R d hprec rho hrho c hc
  let N : Nat := d - j + 1
  have hNL : N ≤ R + 1 := by dsimp [N]; omega
  have hp0 : p.coeff 0 ≠ 0 := by
    intro hp0
    have hprefix :=
      stationary_ringPolynomial_prefix_remainder_mem
        F 1 (R + 1) (by omega) rho hrho p
    have hone :
        (ringPolynomialOfPolynomial F 1 rho p : F) = 0 := by
      simp [ringPolynomialOfPolynomial, hp0]
    have hnum :
        (ringPolynomialOfPolynomial F (R + 1) rho p : F) ∈
          lattice F 1 := by
      simpa [hone] using hprefix
    have hinv : ((rho : F) ^ d)⁻¹ ∈ lattice F (-(d : Int)) := by
      rw [mem_lattice, ord_inv, ord_pow, ord_uniformizer F hrho]
      simp
    have hmodel0 := mul_mem_lattice F hnum hinv
    rw [show (1 : Int) + (-(d : Int)) = 1 - (d : Int) by ring] at hmodel0
    have hmodel :
        (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
            (rho : F) ^ d ∈ lattice F (1 - (d : Int)) := by
      simpa [div_eq_mul_inv] using hmodel0
    have herr :
        c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
            (rho : F) ^ d ∈ lattice F (1 - (d : Int)) := by
      exact lattice_antitone F (by omega) hfull
    have hcmem : c ∈ lattice F (1 - (d : Int)) := by
      have := add_mem_lattice F herr hmodel
      convert this using 1 <;> ring
    rw [mem_lattice, hc] at hcmem
    have hbad : (1 - (d : Int) : Int) ≤ -(d : Int) := by
      exact_mod_cast hcmem
    omega
  let a : Fin (R + 1) → ResidueField F := fun i => p.coeff i.1
  let c0 : (ResidueField F)⸨X⸩ :=
    shiftedFiniteJet (-(d : Int)) R a
  have hc0ord : c0.order = -((d : Nat) : Int) := by
    dsimp [c0]
    exact shiftedFiniteJet_order (-(d : Int)) R a (by simpa [a] using hp0)
  have hscaled :
      PowerSeries.trunc N (scaledLaurentPowerSeries d c0) =
        PowerSeries.trunc N (p : PowerSeries (ResidueField F)) := by
    ext n
    simp only [PowerSeries.coeff_trunc]
    by_cases hn : n < N
    · rw [if_pos hn, if_pos hn]
      have hnR : n < R + 1 := lt_of_lt_of_le hn hNL
      rw [scaledLaurentPowerSeries_shiftedFiniteJet_coeff d R n hnR a]
      simp [a]
    · rw [if_neg hn, if_neg hn]
  have hselected :
      selectedCFieldAtRadius F d j R rho c0 =
        (ringPolynomialOfPolynomial F N rho p : F) / (rho : F) ^ d := by
    simp only [selectedCFieldAtRadius]
    change
      (ringPolynomialOfPolynomial F (R + 1) rho
          (PowerSeries.trunc N (scaledLaurentPowerSeries d c0)) : F) /
          (rho : F) ^ d = _
    rw [hscaled, ringPolynomialOfPolynomial_trunc_eq_prefix F N (R + 1) hNL]
  have hfull' :
      c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
          (rho : F) ^ d ∈ lattice F (1 - (j : Int)) := by
    exact lattice_antitone F (by dsimp [N] at hNL; omega) hfull
  have hprefix :=
    stationary_scaled_ringPolynomial_prefix_remainder_mem
      F N (R + 1) d hNL rho hrho p
  have hprefix' :
      (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
            (rho : F) ^ d -
          (ringPolynomialOfPolynomial F N rho p : F) /
            (rho : F) ^ d ∈ lattice F (1 - (j : Int)) := by
    have hdepth : (N : Int) - (d : Int) = 1 - (j : Int) := by
      dsimp [N]
      push_cast
      omega
    rw [← hdepth]
    exact hprefix
  refine ⟨c0, hc0ord, ?_⟩
  rw [hselected]
  have := add_mem_lattice F hfull' hprefix'
  convert this using 1 <;> ring

theorem base_character_eq_of_coefficient_remainder
    (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (j : Nat) (c cModel u : F)
    (hrem : c - cModel ∈ lattice F (1 - (j : Int)))
    (hu : u ∈ lattice F (j : Int)) :
    (psiF.character (c * u) : Complex) =
      (psiF.character (cModel * u) : Complex) := by
  have herr : (c - cModel) * u ∈ lattice F 1 := by
    have hmul := mul_mem_lattice F hrem hu
    simpa using hmul
  have htriv : psiF.character ((c - cModel) * u) = 1 := by
    apply psiF.isConductor.trivial
    simpa [hcondF] using herr
  rw [show c * u = cModel * u + (c - cModel) * u by ring,
    ContinuousAddChar.map_add_eq_mul, htriv]
  simp

/-- The selected extension model agrees on one stationary Teichmuller
monomial with the norm phase formed from the actual coefficient `c`. -/
theorem selected_Q_actual_C_monomial_agreement
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : Int) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop Int))
    (h3E : ord E (3 : E) = ((3 * e : Int) : WithTop Int))
    (w d j R l : Nat)
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (hjl : j ≤ l) (hld : l ≤ d) (hR : d - j ≤ R)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : Int) - 1)
    (rhoF : ringOfIntegers F)
    (hrhoF : (ValuativeRel.valuation F).IsUniformizer (rhoF : F))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hnormrho : (rhoF : F) = Algebra.norm F (pi : E))
    (c : F) (c0 W0 : (ResidueField F)⸨X⸩)
    (D Q C A : (ResidueField E)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
    (hcrem : c - selectedCFieldAtRadius F d j R rhoF c0 ∈
      lattice F (1 - (j : Int)))
    (hQord : Q.order = -((w + d : Nat) : Int))
    (hD :
      D = shiftedFiniteJet (w : Int) R
        (canonicalExtensionJet E e he h3E w R hprec
          PsiE hPsiE psiE hcondE pi hpi))
    (hW :
      W0 = finiteJet R
        (canonicalBaseJetAtRadius F e he h3F R hprec
          PsiF hPsiF psiF hcondF rhoF hrhoF))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F, PsiE (r z) = PsiF z)
    (hcube : ∀ z : ResidueField E, PsiE (z ^ 3) = PsiE z)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 = residueLaurentTransport r (dilateLaurentThree c0))
    (hA : A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0))
    (z : ResidueField F) :
    (psiE.character
      (selectedQFieldAtRadius E w d j R pi Q *
        ((teichmuller E (r z) : E) * (pi : E) ^ l)) : Complex) =
      (psiF.character
        (c * Algebra.norm F
          ((teichmuller E (r z) : E) * (pi : E) ^ l)) : Complex) := by
  have hmodel :=
    selected_Q_C_model_monomial_agreement
      F E hdeg hres hcharE e he h3F h3E w d j R l hprec hjl hld hR
      PsiF hPsiF PsiE hPsiE psiF hcondF psiE hcondE rhoF hrhoF pi hpi
      hnormrho c0 W0 D Q C A hc0ord hQord hD hW r hr hcompat hcube hDQ hC hA z
  have hnorm :=
    teich_monomial_norm_exact F E hdeg hres hcharE z (pi : E) (l : Int)
  have hnorm' :
      Algebra.norm F
          ((teichmuller E (r z) : E) * (pi : E) ^ l) =
        (teichmuller F z : F) ^ 3 * (rhoF : F) ^ l := by
    rw [hr z]
    simpa [hnormrho] using hnorm
  have hteich : (teichmuller F z : F) ∈ lattice F 0 :=
    (mem_lattice_zero_iff F).2 (teichmuller F z).property
  have hteich3 : (teichmuller F z : F) ^ 3 ∈ lattice F 0 := by
    simpa [pow_succ] using
      mul_mem_lattice F (mul_mem_lattice F hteich hteich) hteich
  have hrhopow : (rhoF : F) ^ l ∈ lattice F (l : Int) := by
    rw [mem_lattice, ord_pow, ord_uniformizer F hrhoF]
    simp
  have hnormMemL :
      Algebra.norm F
          ((teichmuller E (r z) : E) * (pi : E) ^ l) ∈
        lattice F (l : Int) := by
    rw [hnorm']
    simpa using mul_mem_lattice F hteich3 hrhopow
  have hnormMemJ :
      Algebra.norm F
          ((teichmuller E (r z) : E) * (pi : E) ^ l) ∈
        lattice F (j : Int) :=
    lattice_antitone F (by exact_mod_cast hjl) hnormMemL
  have hactual :=
    base_character_eq_of_coefficient_remainder
      F psiF hcondF j c (selectedCFieldAtRadius F d j R rhoF c0)
        (Algebra.norm F
          ((teichmuller E (r z) : E) * (pi : E) ^ l))
        hcrem hnormMemJ
  exact hmodel.trans hactual.symm

/-- Monomial agreement promotes to the entire stationary lattice.  The two
norm-phase laws are explicit inputs; the selected-`Q` phase laws and its deep
triviality are derived here from the additive character and its lattice
bound. -/
theorem selectedQFieldAtRadius_actual_model_evaluation
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : Int) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop Int))
    (h3E : ord E (3 : E) = ((3 * e : Int) : WithTop Int))
    (w d j R : Nat) (hjd : j ≤ d) (hR : d - j ≤ R)
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : Int) - 1)
    (rhoF : ringOfIntegers F)
    (hrhoF : (ValuativeRel.valuation F).IsUniformizer (rhoF : F))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hnormrho : (rhoF : F) = Algebra.norm F (pi : E))
    (c : F) (c0 W0 : (ResidueField F)⸨X⸩)
    (D Q C A : (ResidueField E)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
    (hcrem : c - selectedCFieldAtRadius F d j R rhoF c0 ∈
      lattice F (1 - (j : Int)))
    (hQord : Q.order = -((w + d : Nat) : Int))
    (hD :
      D = shiftedFiniteJet (w : Int) R
        (canonicalExtensionJet E e he h3E w R hprec
          PsiE hPsiE psiE hcondE pi hpi))
    (hW :
      W0 = finiteJet R
        (canonicalBaseJetAtRadius F e he h3F R hprec
          PsiF hPsiF psiF hcondF rhoF hrhoF))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F, PsiE (r z) = PsiF z)
    (hcube : ∀ z : ResidueField E, PsiE (z ^ 3) = PsiE z)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 = residueLaurentTransport r (dilateLaurentThree c0))
    (hA : A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0))
    (hnormAdd : ∀ x y : E,
      x ∈ lattice E (j : Int) → y ∈ lattice E (j : Int) →
      (psiF.character (c * Algebra.norm F (x + y)) : Complex) =
        (psiF.character (c * Algebra.norm F x) : Complex) *
          (psiF.character (c * Algebra.norm F y) : Complex))
    (hnormTriv : ∀ z : E, z ∈ lattice E ((d + 1 : Nat) : Int) →
      (psiF.character (c * Algebra.norm F z) : Complex) = 1) :
    ∀ x : E, x ∈ lattice E (j : Int) →
      (psiE.character (selectedQFieldAtRadius E w d j R pi Q * x) : Complex) =
        (psiF.character (c * Algebra.norm F x) : Complex) := by
  let phi : E → Complex := fun x =>
    (psiE.character (selectedQFieldAtRadius E w d j R pi Q * x) : Complex)
  let psi : E → Complex := fun x =>
    (psiF.character (c * Algebra.norm F x) : Complex)
  have hphi0 : phi 0 = 1 := by simp [phi]
  have hpsi0 : psi 0 = 1 := by simp [psi]
  have hphiAdd : ∀ x y : E,
      x ∈ lattice E (j : Int) → y ∈ lattice E (j : Int) →
        phi (x + y) = phi x * phi y := by
    intro x y hx hy
    simp only [phi, mul_add, ContinuousAddChar.map_add_eq_mul, Units.val_mul]
  have hpsiAdd : ∀ x y : E,
      x ∈ lattice E (j : Int) → y ∈ lattice E (j : Int) →
        psi (x + y) = psi x * psi y := by
    intro x y hx hy
    exact hnormAdd x y hx hy
  have hQmem :=
    selectedQFieldAtRadius_mem_lattice E w d j R hR pi hpi Q
  have hphiTriv : ∀ z : E,
      z ∈ lattice E ((d + 1 : Nat) : Int) → phi z = 1 := by
    intro z hz
    have hprod := mul_mem_lattice E hQmem hz
    have hprod' :
        selectedQFieldAtRadius E w d j R pi Q * z ∈
          lattice E (1 - (w : Int)) := by
      convert hprod using 1 <;> push_cast <;> ring
    have htriv :
        psiE.character (selectedQFieldAtRadius E w d j R pi Q * z) = 1 := by
      apply psiE.isConductor.trivial
      simpa [hcondE] using hprod'
    exact congrArg (fun u : Complexˣ => (u : Complex)) htriv
  have hpsiTriv : ∀ z : E,
      z ∈ lattice E ((d + 1 : Nat) : Int) → psi z = 1 := by
    intro z hz
    exact hnormTriv z hz
  have hmono : ∀ (i : Nat), i < d - j + 1 → ∀ z : ResidueField E,
      phi ((teichmuller E z : E) * (pi : E) ^ (j + i)) =
        psi ((teichmuller E z : E) * (pi : E) ^ (j + i)) := by
    intro i hi z
    let zF : ResidueField F := r.symm z
    have hjl : j ≤ j + i := Nat.le_add_right j i
    have hld : j + i ≤ d := by omega
    have hmonoF :=
      selected_Q_actual_C_monomial_agreement
        F E hdeg hres hcharE e he h3F h3E w d j R (j + i)
        hprec hjl hld hR PsiF hPsiF PsiE hPsiE psiF hcondF psiE hcondE
        rhoF hrhoF pi hpi hnormrho c c0 W0 D Q C A hc0ord hcrem hQord
        hD hW r hr hcompat hcube hDQ hC hA zF
    simpa [phi, psi, zF] using hmonoF
  have hstationaryPrec :
      (((d - j + 1 : Nat) : Int)) ≤ 3 * e := by
    have hnat : d - j + 1 ≤ R + 1 := by omega
    have hnatZ :
        (((d - j + 1 : Nat) : Int)) ≤ (((R + 1 : Nat) : Int)) := by
      exact_mod_cast hnat
    have hz : (((d - j + 1 : Nat) : Int)) ≤ e := hnatZ.trans hprec
    omega
  exact phase_agreement_on_stationary_lattice_of_monomials
    E (3 * e) (by omega) h3E j d hjd hstationaryPrec pi hpi
      phi psi hphi0 hpsi0 hphiAdd hpsiAdd hphiTriv hpsiTriv hmono

end GL3LLC.StationaryFieldFormalEvaluation
