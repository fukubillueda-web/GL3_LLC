import GL3LLC.LaurentSupport
import Mathlib.Tactic

/-!
# Formal cubic residue identity

This file formalizes the new Laurent-series calculation in
Lemma `lem:formal-cubic-residue` of the GL3 manuscript.
No representation-theoretic input is used.
-/

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace GL3LLC.FormalResidue

open GL3LLC.LaurentSupport

local instance (k : Type*) [Field k] [CharP k 3] : CharP (k⸨X⸩) 3 :=
  CharP.of_ringHom_of_ne_zero (HahnSeries.C : k →+* k⸨X⸩) 3 (by norm_num)

/-- The monomial (aU^{-m}). -/
noncomputable def monomial {k : Type*} [Field k] (m : ℤ) (a : k) : k⸨X⸩ :=
  HahnSeries.single (-m) a

/-- The depressed cubic phase (widetilde x=aU^{-m}+C^3). -/
noncomputable def phase {k : Type*} [Field k]
    (m : ℤ) (a : k) (C : k⸨X⸩) : k⸨X⸩ :=
  monomial m a + C ^ 3

/-- The coefficient of (dU/U) in (dlog f). -/
noncomputable def logDerivative {k : Type*} [Field k] (f : k⸨X⸩) : k⸨X⸩ :=
  HahnSeries.single 1 1 * LaurentSeries.derivative k f / f

theorem derivative_monomial {k : Type*} [Field k]
    (m : ℤ) (a : k) :
    LaurentSeries.derivative k (monomial m a) =
      HahnSeries.single (-1) (-(m : k)) * monomial m a := by
  simp [monomial, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_single, zsmul_eq_mul, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc]

theorem derivative_phase {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (a : k) (C : k⸨X⸩) :
    LaurentSeries.derivative k (phase m a C) =
      HahnSeries.single (-1) (-(m : k)) * monomial m a := by
  rw [show phase m a C = monomial m a + C ^ 3 by rfl, map_add,
    derivative_monomial, derivative_cube_zero]
  simp

theorem phase_ne_zero {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0) (C : k⸨X⸩) :
    phase m a C ≠ 0 := by
  exact cubic_phase_ne_zero m hm a ha C

/-- The two terms which later cancel are the logarithmic derivative of
(aU^{-m}/widetilde x^2), up to the scalar (-m). -/
theorem derivative_monomial_div_phase_sq
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0) (C : k⸨X⸩) :
    LaurentSeries.derivative k
        (monomial m a / (phase m a C) ^ 2) =
      HahnSeries.single (-1) (-(m : k)) *
        (monomial m a / (phase m a C) ^ 2 +
          (monomial m a) ^ 2 / (phase m a C) ^ 3) := by
  have hx : phase m a C ≠ 0 := phase_ne_zero m hm a ha C
  rw [derivative_div _ _ (pow_ne_zero 2 hx),
    derivative_monomial]
  have hsquare :
      LaurentSeries.derivative k ((phase m a C) ^ 2) =
        2 * phase m a C *
          (HahnSeries.single (-1) (-(m : k)) * monomial m a) := by
    rw [pow_two, derivative_mul, derivative_phase]
    ring
  rw [hsquare]
  have halg :
      ∀ (t u x : k⸨X⸩), x ≠ 0 →
        (t * u - (u / x ^ 2) * (2 * x * (t * u))) / x ^ 2 =
          t * (u / x ^ 2 + u ^ 2 / x ^ 3) := by
    intro t u x hx'
    have hthree : (3 : k⸨X⸩) = 0 := CharP.cast_eq_zero k⸨X⸩ 3
    field_simp [hx']
    linear_combination (-(t * u ^ 2)) * hthree
  exact halg
    (HahnSeries.single (-1) (-(m : k)))
    (monomial m a) (phase m a C) hx

/-- The coefficient (A^6/D^3) is a cube, hence has zero derivative in
characteristic three. -/
theorem derivative_A6_div_D3_zero
    {k : Type*} [Field k] [CharP k 3]
    (A D : k⸨X⸩) :
    LaurentSeries.derivative k (A ^ 6 / D ^ 3) = 0 := by
  rw [show A ^ 6 = (A ^ 2) ^ 3 by ring, ← div_pow]
  exact derivative_cube_zero _

/-- Multiplying the derivative-cancellation identity by the zero-derivative
coefficient (A^6/D^3) preserves the cancellation of residues. -/
theorem weighted_last_two_log_residues_cancel
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A C D : k⸨X⸩) :
    logResidue
      ((A ^ 6 / D ^ 3) *
        (monomial m a / (phase m a C) ^ 2 +
          (monomial m a) ^ 2 / (phase m a C) ^ 3)) = 0 := by
  let F : k⸨X⸩ := A ^ 6 / D ^ 3
  let q : k⸨X⸩ := monomial m a / (phase m a C) ^ 2
  have hF : LaurentSeries.derivative k F = 0 := by
    simpa [F] using derivative_A6_div_D3_zero A D
  have hq := derivative_monomial_div_phase_sq m hm a ha C
  have hprod := derivative_mul F q
  rw [hF, mul_zero, add_zero] at hprod
  have hres := congrArg residue hprod
  have hres0 : residue (LaurentSeries.derivative k (F * q)) = 0 :=
    residue_derivative_zero _
  rw [hres0] at hres
  have hq' :
      LaurentSeries.derivative k q =
        HahnSeries.single (-1) (-(m : k)) *
          (monomial m a / (phase m a C) ^ 2 +
            (monomial m a) ^ 2 / (phase m a C) ^ 3) := by
    simpa [q] using hq
  rw [hq'] at hres
  have hreorder :
      F * (HahnSeries.single (-1) (-(m : k)) *
          (monomial m a / (phase m a C) ^ 2 +
            (monomial m a) ^ 2 / (phase m a C) ^ 3)) =
        HahnSeries.single (-1) (-(m : k)) *
          (F * (monomial m a / (phase m a C) ^ 2 +
            (monomial m a) ^ 2 / (phase m a C) ^ 3)) := by
    ring
  rw [hreorder, residue_single_neg_one_mul] at hres
  have hmne : (m : k) ≠ 0 := by
    intro hm0
    apply hm
    exact (CharP.intCast_eq_zero_iff k 3 m).mp hm0
  have hnegm : (-(m : k)) ≠ 0 := neg_ne_zero.mpr hmne
  have hz :
      logResidue
        (F * (monomial m a / (phase m a C) ^ 2 +
          (monomial m a) ^ 2 / (phase m a C) ^ 3)) = 0 :=
    (mul_eq_zero.mp hres.symm).resolve_left hnegm
  simpa [F] using hz

/-- Algebraic cubing step in the formal residue calculation. -/
theorem cubic_fraction_expansion
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (a : k) (A C D : k⸨X⸩)
    (hx : phase m a C ≠ 0) (hD : D ≠ 0) :
    (C ^ 2 * A ^ 2 / ((2 : k⸨X⸩) * phase m a C * D)) ^ 3 =
      A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
        ((phase m a C)⁻¹ +
          monomial m a * (phase m a C)⁻¹ ^ 2 +
          (monomial m a) ^ 2 * (phase m a C)⁻¹ ^ 3) := by
  have htwo : (2 : k⸨X⸩) ≠ 0 := by
    intro h2
    have hd : (3 : Nat) ∣ 2 :=
      (CharP.cast_eq_zero_iff k⸨X⸩ 3 2).mp h2
    norm_num at hd
  have hthree : (3 : k⸨X⸩) = 0 := CharP.cast_eq_zero k⸨X⸩ 3
  have hC3 : C ^ 3 = phase m a C - monomial m a := by
    simp [phase]
  field_simp [hx, hD, htwo]
  rw [show C ^ 6 = (C ^ 3) ^ 2 by ring, hC3]
  linear_combination
    -hthree * (A ^ 6 *
      (2 * phase m a C * monomial m a +
        (phase m a C) ^ 2 + (monomial m a) ^ 2))

/-- If a Laurent series has nonnegative order, its negative truncation is zero. -/
theorem truncLT_zero_of_nonnegative_order
    {k : Type*} [Field k] (f : k⸨X⸩) (hf : 0 ≤ f.order) :
    HahnSeries.truncLT 0 f = 0 := by
  ext n
  rw [HahnSeries.coeff_truncLT]
  by_cases hn : n < 0
  · rw [if_pos hn]
    have hno : n < f.order := lt_of_lt_of_le hn hf
    rw [HahnSeries.coeff_eq_zero_of_lt_order hno]
    rfl
  · rw [if_neg hn]
    rfl

/-- The phase order is the smaller of the two distinct orders; in particular
it is at most the order of the monomial term. -/
theorem phase_order_le_monomial
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0) (C : k⸨X⸩) :
    (phase m a C).order ≤ (monomial m a).order := by
  by_cases hC : C = 0
  · subst C
    simp [phase, monomial]
  · have hu : monomial m a ≠ 0 := by simp [monomial, ha]
    have hc3 : C ^ 3 ≠ 0 := pow_ne_zero 3 hC
    have hx : phase m a C ≠ 0 := phase_ne_zero m hm a ha C
    have huord : (monomial m a).order = -m := by
      simp [monomial, HahnSeries.order_single ha]
    have hc3ord : (C ^ 3).order = 3 * C.order := by
      simp [HahnSeries.order_pow]
    have hneq : (monomial m a).order ≠ (C ^ 3).order := by
      rw [huord, hc3ord]
      intro h
      apply hm
      refine ⟨-C.order, ?_⟩
      omega
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hltTop :
          (monomial m a).orderTop < (C ^ 3).orderTop := by
        calc
          (monomial m a).orderTop =
              ((monomial m a).order : WithTop ℤ) :=
            (HahnSeries.order_eq_orderTop_of_ne_zero hu).symm
          _ < ((C ^ 3).order : WithTop ℤ) :=
            (WithTop.coe_lt_coe).2 hlt
          _ = (C ^ 3).orderTop :=
            HahnSeries.order_eq_orderTop_of_ne_zero hc3
      have hxTop := HahnSeries.orderTop_add_eq_left hltTop
      have hxord : (phase m a C).order = (monomial m a).order := by
        apply WithTop.coe_eq_coe.mp
        calc
          ((phase m a C).order : WithTop ℤ) =
              (phase m a C).orderTop :=
            HahnSeries.order_eq_orderTop_of_ne_zero hx
          _ = (monomial m a).orderTop := by
            simpa [phase] using hxTop
          _ = ((monomial m a).order : WithTop ℤ) :=
            (HahnSeries.order_eq_orderTop_of_ne_zero hu).symm
      exact hxord.le
    · have hgtTop :
          (C ^ 3).orderTop < (monomial m a).orderTop := by
        calc
          (C ^ 3).orderTop = ((C ^ 3).order : WithTop ℤ) :=
            (HahnSeries.order_eq_orderTop_of_ne_zero hc3).symm
          _ < ((monomial m a).order : WithTop ℤ) :=
            (WithTop.coe_lt_coe).2 hgt
          _ = (monomial m a).orderTop :=
            HahnSeries.order_eq_orderTop_of_ne_zero hu
      have hxTop := HahnSeries.orderTop_add_eq_right hgtTop
      have hxord : (phase m a C).order = (C ^ 3).order := by
        apply WithTop.coe_eq_coe.mp
        calc
          ((phase m a C).order : WithTop ℤ) =
              (phase m a C).orderTop :=
            HahnSeries.order_eq_orderTop_of_ne_zero hx
          _ = (C ^ 3).orderTop := by
            simpa [phase] using hxTop
          _ = ((C ^ 3).order : WithTop ℤ) :=
            (HahnSeries.order_eq_orderTop_of_ne_zero hc3).symm
      rw [hxord]
      exact hgt.le

/-- The quotient (aU^{-m}/widetilde x) has nonnegative order. -/
theorem monomial_div_phase_order_nonnegative
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0) (C : k⸨X⸩) :
    0 ≤ (monomial m a / phase m a C).order := by
  have hu : monomial m a ≠ 0 := by simp [monomial, ha]
  have hx : phase m a C ≠ 0 := phase_ne_zero m hm a ha C
  have hq : monomial m a / phase m a C ≠ 0 := div_ne_zero hu hx
  have hmul :
      (monomial m a / phase m a C) * phase m a C = monomial m a := by
    field_simp
  have hord := congrArg (fun z : k⸨X⸩ => z.order) hmul
  rw [HahnSeries.order_mul hq hx] at hord
  have hle := phase_order_le_monomial m hm a ha C
  omega



/-- The logarithmic derivative of the depressed cubic phase is the expected
monomial quotient. -/
theorem logDerivative_phase
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (a : k) (C : k⸨X⸩) :
    logDerivative (phase m a C) =
      HahnSeries.single 0 (-(m : k)) *
        (monomial m a / phase m a C) := by
  rw [logDerivative, derivative_phase, div_eq_mul_inv]
  rw [← mul_assoc, HahnSeries.single_mul_single]
  norm_num [div_eq_mul_inv]
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]
  ring

/-- The coefficient of dlog of the phase has no negative powers. -/
theorem logDerivative_phase_order_nonnegative
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0) (C : k⸨X⸩) :
    0 ≤ (logDerivative (phase m a C)).order := by
  have hmne : (m : k) ≠ 0 := by
    intro h0
    apply hm
    exact (CharP.intCast_eq_zero_iff k 3 m).mp h0
  have ht : HahnSeries.single 0 (-(m : k)) ≠ (0 : k⸨X⸩) := by
    simp [hmne]
  have hu : monomial m a ≠ 0 := by simp [monomial, ha]
  have hx : phase m a C ≠ 0 := phase_ne_zero m hm a ha C
  have hq : monomial m a / phase m a C ≠ 0 := div_ne_zero hu hx
  rw [logDerivative_phase]
  rw [HahnSeries.order_mul ht hq, HahnSeries.order_single (neg_ne_zero.mpr hmne)]
  simpa using monomial_div_phase_order_nonnegative m hm a ha C

/-- The inverse monomial needed to rewrite the coefficient B. -/
theorem single_inverse_pair
    {k : Type*} [Field k]
    (m : ℤ) (a : k) (ha : a ≠ 0) :
    HahnSeries.single (-m) a *
        HahnSeries.single m ((m : k) * a⁻¹) =
      (m : k⸨X⸩) := by
  rw [HahnSeries.single_mul_single]
  have haa : a * a⁻¹ = (1 : k) := mul_inv_cancel₀ ha
  rw [show a * ((m : k) * a⁻¹) = (m : k) by
    calc
      a * ((m : k) * a⁻¹) = (m : k) * (a * a⁻¹) := by ring
      _ = (m : k) := by rw [haa, mul_one]]
  norm_num
  exact HahnSeries.single_zero_intCast m

/-- The Laurent coefficient B appearing in the definition of H. -/
noncomputable def residueCoefficient
    {k : Type*} [Field k]
    (m : ℤ) (a : k) (A D : k⸨X⸩) : k⸨X⸩ :=
  (m : k⸨X⸩) * A ^ 6 / (monomial m a * D ^ 3)

/-- The coefficient B is a shifted cube. -/
theorem residueCoefficient_eq_shifted_cube
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (a : k) (ha : a ≠ 0)
    (A D : k⸨X⸩) (hD : D ≠ 0) :
    residueCoefficient m a A D =
      HahnSeries.single m ((m : k) * a⁻¹) * (A ^ 2 / D) ^ 3 := by
  have hu : monomial m a ≠ 0 := by simp [monomial, ha]
  have hs :
      monomial m a * HahnSeries.single m ((m : k) * a⁻¹) =
        (m : k⸨X⸩) := by
    simpa [monomial] using single_inverse_pair m a ha
  dsimp [residueCoefficient]
  field_simp [hu, hD]
  simp only [div_eq_mul_inv]
  rw [mul_assoc, hs]
  ring

/-- Because 3 does not divide m, B has no constant term. -/
theorem residueCoefficient_logResidue_zero
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A D : k⸨X⸩) (hD : D ≠ 0) :
    logResidue (residueCoefficient m a A D) = 0 := by
  rw [residueCoefficient_eq_shifted_cube m a ha A D hD]
  exact coeff_zero_shift_cube (A ^ 2 / D) m hm ((m : k) * a⁻¹)

/-- The negative part H of B. -/
noncomputable def negativeResidueCoefficient
    {k : Type*} [Field k]
    (m : ℤ) (a : k) (A D : k⸨X⸩) : k⸨X⸩ :=
  HahnSeries.truncLT 0 (residueCoefficient m a A D)



/-- If B has zero constant term and L has no negative powers, then only the
negative part of B can contribute to the constant coefficient of B*L. -/
theorem truncation_preserves_logResidue
    {k : Type*} [Field k]
    (B L : k⸨X⸩)
    (hB0 : logResidue B = 0)
    (hL : 0 ≤ L.order) :
    logResidue (B * L) =
      logResidue (HahnSeries.truncLT 0 B * L) := by
  let P : k⟦X⟧ := nonnegativePart B
  let Q : k⟦X⟧ := nonnegativePart L
  have hBdec :
      HahnSeries.truncLT 0 B + (P : k⸨X⸩) = B := by
    simpa [P] using trunc_add_nonnegative B
  have hLtr : HahnSeries.truncLT 0 L = 0 :=
    truncLT_zero_of_nonnegative_order L hL
  have hLdec : (Q : k⸨X⸩) = L := by
    have h := trunc_add_nonnegative L
    rw [hLtr, zero_add] at h
    simpa [Q] using h
  have hP0 : PowerSeries.coeff 0 P = 0 := by
    simpa [P, logResidue, nonnegativePart] using hB0
  have hP0' : PowerSeries.constantCoeff P = 0 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hP0
  have hPQ :
      logResidue ((P : k⸨X⸩) * (Q : k⸨X⸩)) = 0 := by
    rw [← map_mul]
    rw [logResidue]
    have hcoe :
        ((HahnSeries.ofPowerSeries ℤ k) (P * Q)).coeff (0 : ℤ) =
          PowerSeries.coeff 0 (P * Q) := by
      simpa using LaurentSeries.coeff_coe_powerSeries (P * Q) 0
    rw [hcoe, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, hP0', zero_mul]
  calc
    logResidue (B * L) =
        logResidue ((HahnSeries.truncLT 0 B + (P : k⸨X⸩)) *
          (Q : k⸨X⸩)) := by rw [hBdec, hLdec]
    _ = logResidue
        (HahnSeries.truncLT 0 B * (Q : k⸨X⸩) +
          (P : k⸨X⸩) * (Q : k⸨X⸩)) := by
      rw [add_mul]
    _ = logResidue (HahnSeries.truncLT 0 B * (Q : k⸨X⸩)) := by
      have hPQ' :
          ((P : k⸨X⸩) * (Q : k⸨X⸩)).coeff (0 : ℤ) = 0 := by
        simpa [logResidue] using hPQ
      change
        (HahnSeries.truncLT 0 B * (Q : k⸨X⸩) +
          (P : k⸨X⸩) * (Q : k⸨X⸩)).coeff (0 : ℤ) =
        (HahnSeries.truncLT 0 B * (Q : k⸨X⸩)).coeff (0 : ℤ)
      rw [HahnSeries.coeff_add, hPQ', add_zero]
    _ = logResidue (HahnSeries.truncLT 0 B * L) := by
      rw [hLdec]


/-- The first term in the cubed stationary expression is exactly
B times dlog of the depressed cubic phase. -/
theorem residueCoefficient_mul_logDerivative
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A C D : k⸨X⸩) (hD : D ≠ 0) :
    residueCoefficient m a A D * logDerivative (phase m a C) =
      A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) * (phase m a C)⁻¹ := by
  have hu : monomial m a ≠ 0 := by simp [monomial, ha]
  have hx : phase m a C ≠ 0 := phase_ne_zero m hm a ha C
  have hm2 : (m : k⸨X⸩) ^ 2 = 1 :=
    intCast_sq_eq_one_of_not_three_dvd m hm
  have hthree : (3 : k⸨X⸩) = 0 := CharP.cast_eq_zero k⸨X⸩ 3
  have htwo : (2 : k⸨X⸩) = -1 := by
    linear_combination hthree
  rw [logDerivative_phase]
  dsimp [residueCoefficient]
  have hsingle :
      HahnSeries.single 0 (-(m : k)) = (-(m : k⸨X⸩)) := by
    calc
      HahnSeries.single 0 (-(m : k)) =
          HahnSeries.single 0 (((-m : ℤ) : k)) := by
            congr 1
            norm_num
      _ = ((-m : ℤ) : k⸨X⸩) := HahnSeries.single_zero_intCast (-m)
      _ = (-(m : k⸨X⸩)) := by norm_num
  rw [hsingle]
  field_simp [hu, hx, hD]
  rw [htwo] at *
  rw [hm2]
  rw [div_neg, div_one]
  simp

theorem logResidue_neg {k : Type*} [Field k] (f : k⸨X⸩) :
    logResidue (-f) = -logResidue f := by
  rfl

/-- Exact Lean form of manuscript Lemma `lem:formal-cubic-residue`.
The left-hand residue is represented as the constant coefficient of the
coefficient of `dU/U`; the right-hand side uses exactly the negative part
`H` of `m A^6 / (a U^{-m} D^3)`. -/
theorem formal_cubic_residue
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A C D : k⸨X⸩) (hD : D ≠ 0) :
    (logResidue
      (C ^ 2 * A ^ 2 /
        ((2 : k⸨X⸩) * phase m a C * D))) ^ 3 =
      logResidue
        (negativeResidueCoefficient m a A D *
          logDerivative (phase m a C)) := by
  let x := phase m a C
  let u := monomial m a
  let Q := C ^ 2 * A ^ 2 / ((2 : k⸨X⸩) * x * D)
  have hx : x ≠ 0 := by
    simpa [x] using phase_ne_zero m hm a ha C
  have hcube :
      Q ^ 3 =
        A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
          (x⁻¹ + u * x⁻¹ ^ 2 + u ^ 2 * x⁻¹ ^ 3) := by
    simpa [Q, x, u] using
      cubic_fraction_expansion m a A C D
        (phase_ne_zero m hm a ha C) hD
  have hcoeffcube :
      (logResidue Q) ^ 3 = logResidue (Q ^ 3) := by
    symm
    exact coeff_zero_cube Q
  rw [show C ^ 2 * A ^ 2 /
      ((2 : k⸨X⸩) * phase m a C * D) = Q by rfl]
  rw [hcoeffcube, hcube]
  have hthree : (3 : k⸨X⸩) = 0 := CharP.cast_eq_zero k⸨X⸩ 3
  have htwo : (2 : k⸨X⸩) = -1 := by
    linear_combination hthree
  have hcancel :
      logResidue
        (A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
          (u * x⁻¹ ^ 2 + u ^ 2 * x⁻¹ ^ 3)) = 0 := by
    have h0 := weighted_last_two_log_residues_cancel
      m hm a ha A C D
    have heq :
        A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
            (u * x⁻¹ ^ 2 + u ^ 2 * x⁻¹ ^ 3) =
          -(A ^ 6 / D ^ 3 *
            (u / x ^ 2 + u ^ 2 / x ^ 3)) := by
      rw [htwo]
      simp [x, u, div_eq_mul_inv]
    rw [heq, logResidue_neg, h0]
    simp
  have hsplit :
      A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
          (x⁻¹ + u * x⁻¹ ^ 2 + u ^ 2 * x⁻¹ ^ 3) =
        A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) * x⁻¹ +
        A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
          (u * x⁻¹ ^ 2 + u ^ 2 * x⁻¹ ^ 3) := by
    ring
  rw [hsplit]
  have hadd :
      logResidue
        (A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) * x⁻¹ +
          A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
            (u * x⁻¹ ^ 2 + u ^ 2 * x⁻¹ ^ 3)) =
        logResidue (A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) * x⁻¹) := by
    change
      (A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) * x⁻¹ +
        A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
          (u * x⁻¹ ^ 2 + u ^ 2 * x⁻¹ ^ 3)).coeff (0 : ℤ) =
      (A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) * x⁻¹).coeff (0 : ℤ)
    rw [HahnSeries.coeff_add]
    have hc :
        (A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
          (u * x⁻¹ ^ 2 + u ^ 2 * x⁻¹ ^ 3)).coeff (0 : ℤ) = 0 := by
      simpa [logResidue] using hcancel
    rw [hc, add_zero]
  rw [hadd]
  have hfirst :
      residueCoefficient m a A D * logDerivative (phase m a C) =
        A ^ 6 / ((2 : k⸨X⸩) * D ^ 3) *
          (phase m a C)⁻¹ :=
    residueCoefficient_mul_logDerivative m hm a ha A C D hD
  rw [← hfirst]
  have hB0 :=
    residueCoefficient_logResidue_zero m hm a ha A D hD
  have hLnonneg :=
    logDerivative_phase_order_nonnegative m hm a ha C
  have htrunc := truncation_preserves_logResidue
    (residueCoefficient m a A D)
    (logDerivative (phase m a C)) hB0 hLnonneg
  simpa [negativeResidueCoefficient] using htrunc



end GL3LLC.FormalResidue
