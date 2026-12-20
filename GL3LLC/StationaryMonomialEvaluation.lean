import GL3LLC.StationaryFieldFormalEvaluation
import GL3LLC.StrictKappaTransportCompatibility
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries

namespace GL3LLC.StationaryFieldFormalEvaluation

open GL3LLC.TruncatedCorrection
open GL3LLC.LaurentSupport
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.CorrectionFieldJets
open GL3LLC.CorrectionCharacter
open GL3LLC.StrictKappaTransportCompatibility

set_option maxHeartbeats 3000000

theorem scaledLaurent_monomial_truncation_quotient
    {k : Type*} [Field k]
    (w d j R l : ℕ)
    (hjl : j ≤ l) (hld : l ≤ d) (hR : d - j ≤ R)
    (Q : k⸨X⸩)
    (hQord : Q.order = -((w + d : ℕ) : ℤ))
    (z : k) :
    let N := d - j + 1
    let shift := R - (d - l)
    let p : Polynomial k :=
      PowerSeries.trunc N (scaledLaurentPowerSeries (w + d) Q)
    Ideal.Quotient.mk (truncationIdeal k (R + 1))
        (scaledLaurentPowerSeries (w + R)
          (Q * HahnSeries.single (l : ℤ) z)) =
      Ideal.Quotient.mk (truncationIdeal k (R + 1))
        (((PowerSeries.X : PowerSeries k) ^ shift * (p : PowerSeries k)) *
          PowerSeries.C z) := by
  dsimp only
  let N := d - j + 1
  let shift := R - (d - l)
  let p : Polynomial k :=
    PowerSeries.trunc N (scaledLaurentPowerSeries (w + d) Q)
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
  change
    scaledLaurentPowerSeries (w + R) (Q * HahnSeries.single (l : ℤ) z) -
      ((PowerSeries.X : PowerSeries k) ^ shift * (p : PowerSeries k)) *
        PowerSeries.C z ∈
      Ideal.span {(PowerSeries.X : PowerSeries k) ^ (R + 1)}
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub]
  rw [coeff_scaledLaurentPowerSeries]
  rw [HahnSeries.coeff_mul_single]
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow_mul']
  by_cases hsn : shift ≤ n
  · rw [if_pos hsn]
    have hdlR : d - l ≤ R := by omega
    have hshift : shift + (d - l) = R := by
      dsimp [shift]
      omega
    have hrN : n - shift < N := by
      dsimp [N]
      omega
    rw [PowerSeries.coeff_coe_trunc_of_lt hrN]
    rw [coeff_scaledLaurentPowerSeries]
    have hexp :
        (((n - shift : ℕ) : ℤ) - ((w + d : ℕ) : ℤ)) =
          ((n : ℤ) - ((w + R : ℕ) : ℤ)) - (l : ℤ) := by
      push_cast
      omega
    rw [hexp]
    simp
  · rw [if_neg hsn]
    have hlt : n < shift := Nat.lt_of_not_ge hsn
    have he :
        ((n : ℤ) - ((w + R : ℕ) : ℤ)) - (l : ℤ) < Q.order := by
      rw [hQord]
      push_cast
      dsimp [shift] at hlt
      omega
    rw [HahnSeries.coeff_eq_zero_of_lt_order he]
    simp

theorem scaled_model_monomial_congruent_to_formal_truncation
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (w d j R l : ℕ)
    (hjl : j ≤ l) (hld : l ≤ d) (hR : d - j ≤ R)
    (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Q : (ResidueField K)⸨X⸩)
    (hQord : Q.order = -((w + d : ℕ) : ℤ))
    (z : ResidueField K) :
    let N := d - j + 1
    let shift := R - (d - l)
    let pQ : Polynomial (ResidueField K) :=
      PowerSeries.trunc N (scaledLaurentPowerSeries (w + d) Q)
    let Y := Q * HahnSeries.single (l : ℤ) z
    let pY : Polynomial (ResidueField K) :=
      PowerSeries.trunc (R + 1) (scaledLaurentPowerSeries (w + R) Y)
    let num : ringOfIntegers K :=
      ringPolynomialOfPolynomial K (R + 1) pi pQ *
        teichmuller K z * pi ^ shift
    (num : K) / (pi : K) ^ (w + R) -
        (ringPolynomialOfPolynomial K (R + 1) pi pY : K) /
          (pi : K) ^ (w + R) ∈
      lattice K (1 - (w : ℤ)) := by
  dsimp only
  let N := d - j + 1
  let shift := R - (d - l)
  let pQ : Polynomial (ResidueField K) :=
    PowerSeries.trunc N (scaledLaurentPowerSeries (w + d) Q)
  let Y : (ResidueField K)⸨X⸩ := Q * HahnSeries.single (l : ℤ) z
  let pY : Polynomial (ResidueField K) :=
    PowerSeries.trunc (R + 1) (scaledLaurentPowerSeries (w + R) Y)
  let I := IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (R + 1)
  let J := truncationIdeal (ResidueField K) (R + 1)
  let T := truncatedDVREquiv K e he h3 (R + 1)
    (by omega) hprec pi hpi
  let num : ringOfIntegers K :=
    ringPolynomialOfPolynomial K (R + 1) pi pQ *
      teichmuller K z * pi ^ shift
  have hN : N ≤ R + 1 := by
    dsimp [N]
    omega
  have hpQ : pQ.natDegree < R + 1 := by
    have hlt : pQ.natDegree < N := by
      dsimp [pQ]
      have hNpos : 0 < N := by dsimp [N]; omega
      have hN1 : 1 ≤ N := hNpos
      have hEq : N - 1 + 1 = N := Nat.sub_add_cancel hN1
      have hdeg :=
        PowerSeries.natDegree_trunc_lt
          (scaledLaurentPowerSeries (w + d) Q) (N - 1)
      simpa [hEq] using hdeg
    exact lt_of_lt_of_le hlt hN
  have hpY : pY.natDegree < R + 1 := by
    dsimp [pY]
    simpa using
      PowerSeries.natDegree_trunc_lt
        (scaledLaurentPowerSeries (w + R) Y) R
  have hcoordQ :
      T (Ideal.Quotient.mk I
          (ringPolynomialOfPolynomial K (R + 1) pi pQ)) =
        Ideal.Quotient.mk J (pQ : PowerSeries (ResidueField K)) := by
    simpa [I, J, T] using
      truncatedDVREquiv_ringPolynomialOfPolynomial
        K e he h3 (R + 1) (by omega) hprec pi hpi pQ hpQ
  have hcoordYpoly :
      T (Ideal.Quotient.mk I
          (ringPolynomialOfPolynomial K (R + 1) pi pY)) =
        Ideal.Quotient.mk J (pY : PowerSeries (ResidueField K)) := by
    simpa [I, J, T] using
      truncatedDVREquiv_ringPolynomialOfPolynomial
        K e he h3 (R + 1) (by omega) hprec pi hpi pY hpY
  have hformal :=
    scaledLaurent_monomial_truncation_quotient
      w d j R l hjl hld hR Q hQord z
  have htruncY :
      Ideal.Quotient.mk J
          (scaledLaurentPowerSeries (w + R) Y) =
        Ideal.Quotient.mk J (pY : PowerSeries (ResidueField K)) := by
    dsimp [pY]
    simpa [J] using
      powerSeries_quotient_eq_trunc_general
        (ResidueField K) (R + 1) (by omega)
          (scaledLaurentPowerSeries (w + R) Y)
  have hcoordNum :
      T (Ideal.Quotient.mk I num) =
        Ideal.Quotient.mk J
          (((PowerSeries.X : PowerSeries (ResidueField K)) ^ shift *
              (pQ : PowerSeries (ResidueField K))) *
            PowerSeries.C z) := by
    dsimp [num]
    change
      T ((Ideal.Quotient.mk I
          (ringPolynomialOfPolynomial K (R + 1) pi pQ)) *
        (Ideal.Quotient.mk I (teichmuller K z)) *
        (Ideal.Quotient.mk I pi) ^ shift) = _
    rw [map_mul, map_mul, map_pow, hcoordQ]
    rw [truncatedDVREquiv_teichmuller, truncatedDVREquiv_uniformizer]
    change
      (Ideal.Quotient.mk J (pQ : PowerSeries (ResidueField K))) *
          (Ideal.Quotient.mk J (PowerSeries.C z)) *
          (Ideal.Quotient.mk J (PowerSeries.X : PowerSeries (ResidueField K))) ^ shift =
        Ideal.Quotient.mk J
          ((PowerSeries.X : PowerSeries (ResidueField K)) ^ shift *
            (pQ : PowerSeries (ResidueField K)) * PowerSeries.C z)
    rw [map_mul, map_mul, map_pow]
    ring
  have hformal' :
      Ideal.Quotient.mk J
          (((PowerSeries.X : PowerSeries (ResidueField K)) ^ shift *
              (pQ : PowerSeries (ResidueField K))) *
            PowerSeries.C z) =
        Ideal.Quotient.mk J (pY : PowerSeries (ResidueField K)) := by
    have h1 :
        Ideal.Quotient.mk J (scaledLaurentPowerSeries (w + R) Y) =
          Ideal.Quotient.mk J
            (((PowerSeries.X : PowerSeries (ResidueField K)) ^ shift *
                (pQ : PowerSeries (ResidueField K))) *
              PowerSeries.C z) := by
      simpa [N, shift, pQ, Y, J] using hformal
    exact h1.symm.trans htruncY
  have hmk :
      Ideal.Quotient.mk I num =
        Ideal.Quotient.mk I
          (ringPolynomialOfPolynomial K (R + 1) pi pY) := by
    apply T.injective
    rw [hcoordNum, hcoordYpoly]
    exact hformal'
  have hdiff :
      num - ringPolynomialOfPolynomial K (R + 1) pi pY ∈ I := by
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hmk
  have hnum :
      ((num : ringOfIntegers K) : K) -
          (ringPolynomialOfPolynomial K (R + 1) pi pY : K) ∈
        lattice K ((R + 1 : ℕ) : ℤ) := by
    exact (mem_maximalIdeal_pow_iff_mem_lattice K (R + 1)
      (num - ringPolynomialOfPolynomial K (R + 1) pi pY)).1
        (by simpa [I] using hdiff)
  have hinv :
      ((pi : K) ^ (w + R))⁻¹ ∈
        lattice K (-((w + R : ℕ) : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_pow, ord_uniformizer K hpi]
    simp
  have hmul := mul_mem_lattice K hnum hinv
  have hdepth :
      ((R + 1 : ℕ) : ℤ) + (-((w + R : ℕ) : ℤ)) =
        1 - (w : ℤ) := by
    push_cast
    ring
  rw [hdepth] at hmul
  have hid :
      (((num : ringOfIntegers K) : K) -
          (ringPolynomialOfPolynomial K (R + 1) pi pY : K)) *
          ((pi : K) ^ (w + R))⁻¹ =
        (num : K) / (pi : K) ^ (w + R) -
          (ringPolynomialOfPolynomial K (R + 1) pi pY : K) /
            (pi : K) ^ (w + R) := by
    ring
  rw [hid] at hmul
  exact hmul

noncomputable def canonicalBaseJetAtRadius
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (hcond : psi.conductor = -1)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K)) :
    Fin (R + 1) → ResidueField K := fun i =>
  baseJetCoefficient K Psi hPsi psi e (i.1 : ℤ) he h3 hcond
    (by
      have hi : i.1 + 1 ≤ R + 1 := by omega
      have hiZ : (i.1 : ℤ) + 1 ≤ ((R + 1 : ℕ) : ℤ) := by
        exact_mod_cast hi
      exact hiZ.trans hprec)
    ((rho : K) ^ (R - i.1) / (rho : K) ^ R)
    (by
      have hi : i.1 ≤ R := by omega
      have hz :
          ((R - i.1 : ℕ) : ℤ) - (R : ℤ) = -(i.1 : ℤ) := by
        push_cast
        omega
      rw [ord_div, ord_pow, ord_pow, ord_uniformizer K hrho]
      norm_num
      have hz' := congrArg (fun z : ℤ => (z : WithTop ℤ)) hz
      simpa using hz')

theorem canonicalBaseJetAtRadius_spec
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (hcond : psi.conductor = -1)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K))
    (i : Fin (R + 1)) (z : ResidueField K) :
    (Psi (canonicalBaseJetAtRadius K e he h3 R hprec
        Psi hPsi psi hcond rho hrho i * z) : ℂ) =
      (psi.character
        ((teichmuller K z : K) *
          ((rho : K) ^ (R - i.1) / (rho : K) ^ R)) : ℂ) := by
  unfold canonicalBaseJetAtRadius
  exact baseJetCoefficient_spec K Psi hPsi psi e
    (i.1 : ℤ) he h3 hcond
    (by
      have hi : i.1 + 1 ≤ R + 1 := by omega
      have hiZ : (i.1 : ℤ) + 1 ≤ ((R + 1 : ℕ) : ℤ) := by
        exact_mod_cast hi
      exact hiZ.trans hprec)
    ((rho : K) ^ (R - i.1) / (rho : K) ^ R)
    (by
      have hi : i.1 ≤ R := by omega
      have hz :
          ((R - i.1 : ℕ) : ℤ) - (R : ℤ) = -(i.1 : ℤ) := by
        push_cast
        omega
      rw [ord_div, ord_pow, ord_pow, ord_uniformizer K hrho]
      norm_num
      have hz' := congrArg (fun z : ℤ => (z : WithTop ℤ)) hz
      simpa using hz') z

theorem baseLocalAddChar_eq_logResidue_of_common_polynomial
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (hcond : psi.conductor = -1)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K))
    (y : K) (p : Polynomial (ResidueField K))
    (hcongr :
      y - (ringPolynomialOfPolynomial K (R + 1) rho p : K) /
          (rho : K) ^ R ∈ lattice K 1)
    (Y : (ResidueField K)⸨X⸩)
    (hquot :
      Ideal.Quotient.mk (truncationIdeal (ResidueField K) (R + 1))
          (scaledLaurentPowerSeries R Y) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField K) (R + 1))
          (p : PowerSeries (ResidueField K))) :
    (psi.character y : ℂ) =
      (Psi (logResidue
        (finiteJet R
          (canonicalBaseJetAtRadius K e he h3 R hprec
            Psi hPsi psi hcond rho hrho) * Y)) : ℂ) := by
  let D := canonicalBaseJetAtRadius K e he h3 R hprec
    Psi hPsi psi hcond rho hrho
  let s : Fin (R + 1) → K :=
    fun r => (rho : K) ^ r.1 / (rho : K) ^ R
  have hspec : ∀ r : Fin (R + 1), ∀ z : ResidueField K,
      (Psi (D r.rev * z) : ℂ) =
        (psi.character ((teichmuller K z : K) * s r) : ℂ) := by
    intro r z
    have hs := canonicalBaseJetAtRadius_spec
      K e he h3 R hprec Psi hPsi psi hcond rho hrho r.rev z
    have hval := Fin.val_rev r
    have hrev : R - r.rev.1 = r.1 := by omega
    have hrr : R - (R - r.1) = r.1 := by omega
    dsimp [D, s]
    simpa [hrev, hrr] using hs
  have hsum :
      ∑ r : Fin (R + 1),
          (teichmuller K (p.coeff r.1) : K) * s r =
        (ringPolynomialOfPolynomial K (R + 1) rho p : K) /
          (rho : K) ^ R := by
    simpa [s] using
      (scaledRingPolynomial_eq_fin_sum K (R + 1) R rho p).symm
  have hfield :
      (psi.character y : ℂ) =
        (Psi (∑ r : Fin (R + 1), D r.rev * p.coeff r.1) : ℂ) := by
    apply localAddChar_eval_of_finite_teich_jet
      K psi Psi s (fun r => D r.rev) (fun r => p.coeff r.1) hspec y
    rw [hsum]
    simpa [hcond] using hcongr
  have hformal := logResidue_eq_reverse_digit_sum_of_scaled_quotient
    0 R D Y p
    (by simpa using hquot)
  calc
    (psi.character y : ℂ) =
        (Psi (∑ r : Fin (R + 1), D r.rev * p.coeff r.1) : ℂ) := hfield
    _ = (Psi (logResidue
        (shiftedFiniteJet (0 : ℤ) R D * Y)) : ℂ) := by
      exact congrArg (fun t : ResidueField K => (Psi t : ℂ)) hformal.symm
    _ = (Psi (logResidue (finiteJet R D * Y)) : ℂ) := by
      simp [shiftedFiniteJet]

theorem baseLocalAddChar_eq_logResidue_of_formal_truncation
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (hcond : psi.conductor = -1)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K))
    (y : K) (Y : (ResidueField K)⸨X⸩)
    (hcongr :
      y -
        (ringPolynomialOfPolynomial K (R + 1) rho
          (PowerSeries.trunc (R + 1)
            (scaledLaurentPowerSeries R Y)) : K) /
          (rho : K) ^ R ∈ lattice K 1) :
    (psi.character y : ℂ) =
      (Psi (logResidue
        (finiteJet R
          (canonicalBaseJetAtRadius K e he h3 R hprec
            Psi hPsi psi hcond rho hrho) * Y)) : ℂ) := by
  let v : PowerSeries (ResidueField K) := scaledLaurentPowerSeries R Y
  let p : Polynomial (ResidueField K) := PowerSeries.trunc (R + 1) v
  have hquot :
      Ideal.Quotient.mk (truncationIdeal (ResidueField K) (R + 1)) v =
        Ideal.Quotient.mk (truncationIdeal (ResidueField K) (R + 1))
          (p : PowerSeries (ResidueField K)) :=
    powerSeries_quotient_eq_trunc_general
      (ResidueField K) (R + 1) (by omega) v
  exact baseLocalAddChar_eq_logResidue_of_common_polynomial
    K e he h3 R hprec Psi hPsi psi hcond rho hrho y p
      (by simpa [p, v] using hcongr) Y
      (by simpa [p, v] using hquot)

noncomputable def selectedQFieldAtRadius
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (w d j R : Nat)
    (pi : ringOfIntegers K)
    (Q : (ResidueField K)⸨X⸩) : K :=
  let N := d - j + 1
  let pQ : Polynomial (ResidueField K) :=
    PowerSeries.trunc N (scaledLaurentPowerSeries (w + d) Q)
  (ringPolynomialOfPolynomial K (R + 1) pi pQ : K) /
    (pi : K) ^ (w + d)

theorem selectedQFieldAtRadius_mem_lattice
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (w d j R : Nat)
    (hR : d - j ≤ R)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Q : (ResidueField K)⸨X⸩) :
    selectedQFieldAtRadius K w d j R pi Q ∈
      lattice K (-((w + d : Nat) : Int)) := by
  let N := d - j + 1
  let pQ : Polynomial (ResidueField K) :=
    PowerSeries.trunc N (scaledLaurentPowerSeries (w + d) Q)
  have hNle : N ≤ R + 1 := by
    dsimp [N]
    omega
  have hNpos : 0 < N := by
    dsimp [N]
    omega
  have hpQ : pQ.natDegree < R + 1 := by
    have hN1 : 1 ≤ N := hNpos
    have hEq : N - 1 + 1 = N := Nat.sub_add_cancel hN1
    have hdeg :=
      PowerSeries.natDegree_trunc_lt
        (scaledLaurentPowerSeries (w + d) Q) (N - 1)
    have hlt : pQ.natDegree < N := by
      dsimp [pQ]
      simpa [hEq] using hdeg
    exact lt_of_lt_of_le hlt hNle
  let z : ringOfIntegers K :=
    ringPolynomialOfPolynomial K (R + 1) pi pQ
  have hz : (z : K) ∈ lattice K 0 :=
    (mem_lattice_zero_iff K).2 z.property
  have hinv :
      ((pi : K) ^ (w + d))⁻¹ ∈
        lattice K (-((w + d : Nat) : Int)) := by
    rw [mem_lattice, ord_inv, ord_pow, ord_uniformizer K hpi]
    simp
  have hmul := mul_mem_lattice K hz hinv
  simpa [selectedQFieldAtRadius, N, pQ, z, div_eq_mul_inv] using hmul

theorem selectedQFieldAtRadius_monomial_character
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : Int) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : Int) : WithTop Int))
    (w d j R l : Nat)
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (hjl : j ≤ l) (hld : l ≤ d) (hR : d - j ≤ R)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (hcond : psi.conductor = (w : Int) - 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Q : (ResidueField K)⸨X⸩)
    (hQord : Q.order = -((w + d : Nat) : Int))
    (z : ResidueField K) :
    (psi.character
      (selectedQFieldAtRadius K w d j R pi Q *
        ((teichmuller K z : K) * (pi : K) ^ l)) : Complex) =
      (Psi (logResidue
        (shiftedFiniteJet (w : Int) R
          (canonicalExtensionJet K e he h3 w R hprec
            Psi hPsi psi hcond pi hpi) *
          (Q * HahnSeries.single (l : Int) z))) : Complex) := by
  let N := d - j + 1
  let shift := R - (d - l)
  let pQ : Polynomial (ResidueField K) :=
    PowerSeries.trunc N (scaledLaurentPowerSeries (w + d) Q)
  let Y : (ResidueField K)⸨X⸩ := Q * HahnSeries.single (l : Int) z
  let num : ringOfIntegers K :=
    ringPolynomialOfPolynomial K (R + 1) pi pQ *
      teichmuller K z * pi ^ shift
  have hraw :=
    scaled_model_monomial_congruent_to_formal_truncation
      K (3 * e) (by omega) h3 w d j R l
      hjl hld hR (by omega) pi hpi Q hQord z
  have hpi0 : (pi : K) ≠ 0 := hpi.ne_zero
  have hpow :
      (pi : K) ^ l * (pi : K) ^ (w + R) =
        (pi : K) ^ (w + d) * (pi : K) ^ shift := by
    rw [← _root_.pow_add, ← _root_.pow_add]
    congr 1
    dsimp [shift]
    omega
  have hfieldEq :
      selectedQFieldAtRadius K w d j R pi Q *
          ((teichmuller K z : K) * (pi : K) ^ l) =
        (num : K) / (pi : K) ^ (w + R) := by
    dsimp [selectedQFieldAtRadius, N, pQ, num]
    field_simp [hpi0]
    calc
      _ = (ringPolynomialOfPolynomial K (R + 1) pi
              (PowerSeries.trunc (d - j + 1)
                (scaledLaurentPowerSeries (w + d) Q)) : K) *
            (teichmuller K z : K) *
            ((pi : K) ^ l * (pi : K) ^ (w + R)) := by ring
      _ = (ringPolynomialOfPolynomial K (R + 1) pi
              (PowerSeries.trunc (d - j + 1)
                (scaledLaurentPowerSeries (w + d) Q)) : K) *
            (teichmuller K z : K) *
            ((pi : K) ^ (w + d) * (pi : K) ^ shift) := by rw [hpow]
      _ = _ := by ring
  have hcongr :
      selectedQFieldAtRadius K w d j R pi Q *
          ((teichmuller K z : K) * (pi : K) ^ l) -
        (ringPolynomialOfPolynomial K (R + 1) pi
          (PowerSeries.trunc (R + 1)
            (scaledLaurentPowerSeries (w + R) Y)) : K) /
          (pi : K) ^ (w + R) ∈
        lattice K (1 - (w : Int)) := by
    rw [hfieldEq]
    exact hraw
  exact localAddChar_eq_logResidue_of_formal_truncation
    K e he h3 w R hprec Psi hPsi psi hcond pi hpi
      (selectedQFieldAtRadius K w d j R pi Q *
        ((teichmuller K z : K) * (pi : K) ^ l))
      Y
      hcongr

noncomputable def selectedCFieldAtRadius
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (d j R : Nat)
    (rho : ringOfIntegers K)
    (c0 : (ResidueField K)⸨X⸩) : K :=
  let N := d - j + 1
  let pC : Polynomial (ResidueField K) :=
    PowerSeries.trunc N (scaledLaurentPowerSeries d c0)
  (ringPolynomialOfPolynomial K (R + 1) rho pC : K) /
    (rho : K) ^ d

theorem selectedCFieldAtRadius_monomial_character
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : Int) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop Int))
    (d j R l : Nat)
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (hjl : j ≤ l) (hld : l ≤ d) (hR : d - j ≤ R)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (hcond : psi.conductor = -1)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K))
    (c0 : (ResidueField K)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
    (z : ResidueField K) :
    (psi.character
      (selectedCFieldAtRadius K d j R rho c0 *
        ((teichmuller K z : K) * (rho : K) ^ l)) : Complex) =
      (Psi (logResidue
        (finiteJet R
          (canonicalBaseJetAtRadius K e he h3 R hprec
            Psi hPsi psi hcond rho hrho) *
          (c0 * HahnSeries.single (l : Int) z))) : Complex) := by
  let N := d - j + 1
  let shift := R - (d - l)
  let pC : Polynomial (ResidueField K) :=
    PowerSeries.trunc N (scaledLaurentPowerSeries d c0)
  let Y : (ResidueField K)⸨X⸩ := c0 * HahnSeries.single (l : Int) z
  let num : ringOfIntegers K :=
    ringPolynomialOfPolynomial K (R + 1) rho pC *
      teichmuller K z * rho ^ shift
  have hraw :=
    scaled_model_monomial_congruent_to_formal_truncation
      K e he h3 0 d j R l hjl hld hR hprec rho hrho c0
        (by simpa using hc0ord) z
  have hrho0 : (rho : K) ≠ 0 := hrho.ne_zero
  have hpow :
      (rho : K) ^ l * (rho : K) ^ R =
        (rho : K) ^ d * (rho : K) ^ shift := by
    rw [← _root_.pow_add, ← _root_.pow_add]
    congr 1
    dsimp [shift]
    omega
  have hfieldEq :
      selectedCFieldAtRadius K d j R rho c0 *
          ((teichmuller K z : K) * (rho : K) ^ l) =
        (num : K) / (rho : K) ^ R := by
    dsimp [selectedCFieldAtRadius, N, pC, num]
    field_simp [hrho0]
    calc
      _ = (ringPolynomialOfPolynomial K (R + 1) rho
              (PowerSeries.trunc (d - j + 1)
                (scaledLaurentPowerSeries d c0)) : K) *
            (teichmuller K z : K) *
            ((rho : K) ^ l * (rho : K) ^ R) := by ring
      _ = (ringPolynomialOfPolynomial K (R + 1) rho
              (PowerSeries.trunc (d - j + 1)
                (scaledLaurentPowerSeries d c0)) : K) *
            (teichmuller K z : K) *
            ((rho : K) ^ d * (rho : K) ^ shift) := by rw [hpow]
      _ = _ := by ring
  have hcongr :
      selectedCFieldAtRadius K d j R rho c0 *
          ((teichmuller K z : K) * (rho : K) ^ l) -
        (ringPolynomialOfPolynomial K (R + 1) rho
          (PowerSeries.trunc (R + 1)
            (scaledLaurentPowerSeries R Y)) : K) /
          (rho : K) ^ R ∈ lattice K 1 := by
    rw [hfieldEq]
    simpa [Y, num, pC, N, shift] using hraw
  exact baseLocalAddChar_eq_logResidue_of_formal_truncation
    K e he h3 R hprec Psi hPsi psi hcond rho hrho
      (selectedCFieldAtRadius K d j R rho c0 *
        ((teichmuller K z : K) * (rho : K) ^ l))
      Y hcongr

theorem teich_monomial_norm_exact
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (z : ResidueField F) (pi : E) (l : ℤ) :
    Algebra.norm F
        ((teichmuller E (extensionResidueMap F E z) : E) * pi ^ l) =
      (teichmuller F z : F) ^ 3 * (Algebra.norm F pi) ^ l := by
  have hO := teichmuller_algebraMap_eq_of_residue_char_three
    F E hres hcharE z
  have hfield :
      algebraMap F E (teichmuller F z : F) =
        (teichmuller E (extensionResidueMap F E z) : E) := by
    have hval := congrArg (fun x : ringOfIntegers E => (x : E)) hO
    simpa using hval
  exact exact_monomial_norm F E hdeg
    (teichmuller F z : F)
    (teichmuller E (extensionResidueMap F E z) : E)
    pi l hfield

def tripleInt : ℤ →+ ℤ where
  toFun n := 3 * n
  map_zero' := by simp
  map_add' := by intro a b; ring

theorem tripleInt_injective : Function.Injective tripleInt := by
  intro a b h
  dsimp [tripleInt] at h
  omega

theorem tripleInt_le_iff (a b : ℤ) :
    tripleInt a ≤ tripleInt b ↔ a ≤ b := by
  dsimp [tripleInt]
  omega

def tripleIntOrderEmbedding : ℤ ↪o ℤ where
  toFun := tripleInt
  inj' := tripleInt_injective
  map_rel_iff' := by
    intro a b
    change tripleInt a ≤ tripleInt b ↔ a ≤ b
    exact tripleInt_le_iff a b

noncomputable def dilateLaurentThree {k : Type*} [Field k] :
    k⸨X⸩ →+* k⸨X⸩ :=
  HahnSeries.embDomainRingHom tripleInt tripleInt_injective tripleInt_le_iff

theorem dilateLaurentThree_single
    {k : Type*} [Field k] (n : ℤ) (a : k) :
    dilateLaurentThree (HahnSeries.single n a) =
      HahnSeries.single (3 * n) a := by
  unfold dilateLaurentThree HahnSeries.embDomainRingHom
  change HahnSeries.embDomain
      ⟨⟨tripleInt, tripleInt_injective⟩, tripleInt_le_iff _ _⟩
      (HahnSeries.single n a) = _
  rw [HahnSeries.embDomain_single]
  rfl

theorem dilateLaurentThree_finiteJet
    {k : Type*} [Field k]
    (R : ℕ) (c : Fin (R + 1) → k) :
    dilateLaurentThree (finiteJet R c) =
      dilatedFiniteJet R c := by
  classical
  unfold finiteJet dilatedFiniteJet
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact dilateLaurentThree_single (i.1 : ℤ) (c i)

theorem dilateLaurentThree_shiftedFiniteJet
    {k : Type*} [Field k]
    (s : ℤ) (R : ℕ) (c : Fin (R + 1) → k) :
    dilateLaurentThree (shiftedFiniteJet s R c) =
      HahnSeries.single (3 * s) 1 * dilatedFiniteJet R c := by
  rw [shiftedFiniteJet, map_mul, dilateLaurentThree_single,
    dilateLaurentThree_finiteJet]

theorem logResidue_dilateLaurentThree
    {k : Type*} [Field k] (f : k⸨X⸩) :
    GL3LLC.LaurentSupport.logResidue (dilateLaurentThree f) =
      GL3LLC.LaurentSupport.logResidue f := by
  unfold GL3LLC.LaurentSupport.logResidue dilateLaurentThree
    HahnSeries.embDomainRingHom
  rw [show (0 : ℤ) = tripleInt 0 by rfl]
  exact HahnSeries.embDomain_coeff

theorem residueTransport_logResidue
    {k k' : Type*} [Field k] [Field k']
    (rho : k' ≃+* k) (f : k'⸨X⸩) :
    GL3LLC.LaurentSupport.logResidue
        (GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport rho f) =
      rho (GL3LLC.LaurentSupport.logResidue f) := by
  rfl

theorem formal_character_dilate_transport
    {k k' : Type*} [Field k] [Field k']
    (rho : k' ≃+* k)
    (Psi : AddChar k ℂˣ) (Psi' : AddChar k' ℂˣ)
    (hPsi : ∀ z : k', Psi (rho z) = Psi' z)
    (f : k'⸨X⸩) :
    Psi (GL3LLC.LaurentSupport.logResidue
      (GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport rho
        (dilateLaurentThree f))) =
      Psi' (GL3LLC.LaurentSupport.logResidue f) := by
  rw [residueTransport_logResidue, logResidue_dilateLaurentThree]
  exact hPsi _

theorem formal_cubic_model_matches_base_monomial
    {kF kE : Type*} [Field kF] [Field kE]
    (hcharE : CharP kE 3)
    (rho : kF ≃+* kE)
    (PsiE : AddChar kE ℂˣ) (PsiF : AddChar kF ℂˣ)
    (hcompat : ∀ z : kF, PsiE (rho z) = PsiF z)
    (hcubeChar : ∀ z : kE, PsiE (z ^ 3) = PsiE z)
    (D Q C A cbase Wbase : kE⸨X⸩)
    (c0 W0 : kF⸨X⸩)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport rho
        (dilateLaurentThree c0))
    (hA : A ^ 3 =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport rho
        (dilateLaurentThree W0))
    (hcbase : cbase =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport rho
        (dilateLaurentThree c0))
    (hWbase : Wbase =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport rho
        (dilateLaurentThree W0))
    (l : ℤ) (z : kF) :
    PsiE (GL3LLC.LaurentSupport.logResidue
      (D * Q * HahnSeries.single l (rho z))) =
      PsiF (GL3LLC.LaurentSupport.logResidue
        (c0 * W0 * HahnSeries.single l (z ^ 3))) := by
  letI := hcharE
  let T := GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport rho
  let Xb : kF⸨X⸩ := HahnSeries.single l (z ^ 3)
  let Xe : kE⸨X⸩ := HahnSeries.single l (rho z)
  have hX :
      Xe ^ 3 = T (dilateLaurentThree Xb) := by
    dsimp [Xe, Xb, T]
    rw [HahnSeries.single_pow, dilateLaurentThree_single]
    change HahnSeries.single (3 * l) ((rho z) ^ 3) =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport rho
        (HahnSeries.single (3 * l) (z ^ 3))
    apply HahnSeries.ext
    funext n
    by_cases hn : n = 3 * l
    · subst n
      simp [GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport,
        HahnSeries.coeff_single, rho.map_pow]
    · simp [GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport,
        HahnSeries.coeff_single, hn]
  have hwhole :
      (D * Q * Xe) ^ 3 =
        T (dilateLaurentThree (c0 * W0 * Xb)) := by
    calc
      (D * Q * Xe) ^ 3 = (D * Q) ^ 3 * Xe ^ 3 := by rw [mul_pow]
      _ = (C * A) ^ 3 * Xe ^ 3 := by rw [hDQ]
      _ = C ^ 3 * A ^ 3 * Xe ^ 3 := by rw [mul_pow]
      _ = T (dilateLaurentThree c0) *
          T (dilateLaurentThree W0) *
          T (dilateLaurentThree Xb) := by rw [hC, hA, hX]
      _ = T (dilateLaurentThree (c0 * W0 * Xb)) := by
        change _ =
          GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport rho
            (dilateLaurentThree (c0 * W0 * Xb))
        rw [map_mul, map_mul, map_mul, map_mul]
  have hcoeff :
      (GL3LLC.LaurentSupport.logResidue (D * Q * Xe)) ^ 3 =
        GL3LLC.LaurentSupport.logResidue ((D * Q * Xe) ^ 3) := by
    symm
    exact GL3LLC.LaurentSupport.coeff_zero_cube (D * Q * Xe)
  calc
    PsiE (GL3LLC.LaurentSupport.logResidue
        (D * Q * HahnSeries.single l (rho z))) =
      PsiE ((GL3LLC.LaurentSupport.logResidue (D * Q * Xe)) ^ 3) := by
        dsimp [Xe]
        symm
        exact hcubeChar _
    _ = PsiE (GL3LLC.LaurentSupport.logResidue ((D * Q * Xe) ^ 3)) := by
      rw [hcoeff]
    _ = PsiE (GL3LLC.LaurentSupport.logResidue
        (T (dilateLaurentThree (c0 * W0 * Xb)))) := by rw [hwhole]
    _ = PsiF (GL3LLC.LaurentSupport.logResidue (c0 * W0 * Xb)) := by
      exact formal_character_dilate_transport rho PsiE PsiF hcompat
        (c0 * W0 * Xb)
    _ = _ := by rfl

theorem selected_Q_C_model_monomial_agreement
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
    (c0 W0 : (ResidueField F)⸨X⸩)
    (D Q C A : (ResidueField E)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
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
        (selectedCFieldAtRadius F d j R rhoF c0 *
          Algebra.norm F
            ((teichmuller E (r z) : E) * (pi : E) ^ l)) : Complex) := by
  have hq :=
    selectedQFieldAtRadius_monomial_character
      E e he h3E w d j R l hprec hjl hld hR
      PsiE hPsiE psiE hcondE pi hpi Q hQord (r z)
  have hc :=
    selectedCFieldAtRadius_monomial_character
      F e he h3F d j R l hprec hjl hld hR
      PsiF hPsiF psiF hcondF rhoF hrhoF c0 hc0ord (z ^ 3)
  have hformal :=
    formal_cubic_model_matches_base_monomial
      hcharE r
      (GL3LLC.ResidualCharThree.finiteAddCharToUnits PsiE)
      (GL3LLC.ResidualCharThree.finiteAddCharToUnits PsiF)
      (fun x => by apply Units.ext; exact hcompat x)
      (fun x => by apply Units.ext; exact hcube x)
      D Q C A
      (residueLaurentTransport r (dilateLaurentThree c0))
      (residueLaurentTransport r (dilateLaurentThree W0))
      c0 W0 hDQ hC hA rfl rfl (l : Int) z
  have hnorm :=
    teich_monomial_norm_exact
      F E hdeg hres hcharE z (pi : E) (l : Int)
  have hnorm' :
      Algebra.norm F
          ((teichmuller E (r z) : E) * (pi : E) ^ l) =
        (teichmuller F (z ^ 3) : F) * (rhoF : F) ^ l := by
    rw [hr z]
    simpa [hnormrho] using hnorm
  rw [hq, hnorm', hc]
  have hleft :
      logResidue
          (shiftedFiniteJet (w : Int) R
              (canonicalExtensionJet E e he h3E w R hprec
                PsiE hPsiE psiE hcondE pi hpi) *
            (Q * HahnSeries.single (l : Int) (r z))) =
        logResidue (D * Q * HahnSeries.single (l : Int) (r z)) := by
    rw [hD]
    congr 1
    ring
  have hright :
      logResidue
          (finiteJet R
              (canonicalBaseJetAtRadius F e he h3F R hprec
                PsiF hPsiF psiF hcondF rhoF hrhoF) *
            (c0 * HahnSeries.single (l : Int) (z ^ 3))) =
        logResidue (c0 * W0 * HahnSeries.single (l : Int) (z ^ 3)) := by
    rw [hW]
    congr 1
    ring
  rw [hleft, hright]
  exact congrArg (fun u : ℂˣ => (u : ℂ)) hformal

end GL3LLC.StationaryFieldFormalEvaluation
