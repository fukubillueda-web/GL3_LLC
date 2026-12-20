import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Basic

/-!
# Laurent-series support for the new GL3 calculations

This file contains lightweight formal Laurent-series lemmas used in the
mixed-characteristic correction arguments. They are proved here from Mathlib;
no GL3 result is assumed.
-/

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace GL3LLC.LaurentSupport

def residue {k : Type*} [Field k] (f : k⸨X⸩) : k :=
  f.coeff (-1)

def logResidue {k : Type*} [Field k] (f : k⸨X⸩) : k :=
  f.coeff 0

local instance (k : Type*) [Field k] [CharP k 3] : CharP (k⸨X⸩) 3 :=
  CharP.of_ringHom_of_ne_zero (HahnSeries.C : k →+* k⸨X⸩) 3 (by norm_num)

def nonnegativePart {k : Type*} [Field k] (f : k⸨X⸩) : k⟦X⟧ :=
  PowerSeries.mk fun n => f.coeff n

@[simp] theorem coeff_nonnegativePart {k : Type*} [Field k]
    (f : k⸨X⸩) (n : Nat) :
    PowerSeries.coeff n (nonnegativePart f) = f.coeff n := by
  simp [nonnegativePart]

theorem trunc_add_nonnegative {k : Type*} [Field k] (f : k⸨X⸩) :
    HahnSeries.truncLT 0 f + (nonnegativePart f : k⸨X⸩) = f := by
  ext n
  cases n with
  | ofNat n =>
      simp [HahnSeries.coeff_truncLT, coeff_nonnegativePart]
  | negSucc n =>
      simp [HahnSeries.coeff_truncLT, PowerSeries.coeff_coe]

theorem coeff_zero_trunc_cube {k : Type*} [Field k]
    (f : k⸨X⸩) :
    (HahnSeries.truncLT 0 f ^ 3).coeff 0 = 0 := by
  let N := HahnSeries.truncLT 0 f
  by_contra h
  have hmem : (0 : Int) ∈ (N ^ 3).support := (HahnSeries.mem_support _ _).2 h
  rw [pow_three] at hmem
  have houter := HahnSeries.support_mul_subset hmem
  rw [Set.mem_add] at houter
  obtain ⟨i, hi, jk, hjk, hsum⟩ := houter
  have hinner := HahnSeries.support_mul_subset hjk
  rw [Set.mem_add] at hinner
  obtain ⟨j, hj, ell, hell, hjksum⟩ := hinner
  have hi0 : i < 0 := by
    change i ∈ (HahnSeries.truncLT 0 f).support at hi
    rw [HahnSeries.support_truncLT] at hi
    exact hi.2
  have hj0 : j < 0 := by
    change j ∈ (HahnSeries.truncLT 0 f).support at hj
    rw [HahnSeries.support_truncLT] at hj
    exact hj.2
  have hell0 : ell < 0 := by
    change ell ∈ (HahnSeries.truncLT 0 f).support at hell
    rw [HahnSeries.support_truncLT] at hell
    exact hell.2
  omega

theorem coeff_zero_cube {k : Type*} [Field k] [CharP k 3]
    (f : k⸨X⸩) :
    (f ^ 3).coeff 0 = (f.coeff 0) ^ 3 := by
  let N : k⸨X⸩ := HahnSeries.truncLT 0 f
  let P : k⟦X⟧ := nonnegativePart f
  have hdecomp : N + (P : k⸨X⸩) = f := by
    simpa [N, P] using trunc_add_nonnegative f
  have hP0 : ((P : k⸨X⸩).coeff (0 : ℤ)) = f.coeff 0 := by
    calc
      ((P : k⸨X⸩).coeff (0 : ℤ)) = PowerSeries.coeff 0 P := by
        simpa using (LaurentSeries.coeff_coe_powerSeries P 0)
      _ = f.coeff 0 := by simp [P, nonnegativePart]
  calc
    (f ^ 3).coeff 0 =
        ((N + (P : k⸨X⸩)) ^ 3).coeff 0 := by rw [hdecomp]
    _ = (N ^ 3).coeff 0 + (((P : k⸨X⸩) ^ 3).coeff 0) := by
      rw [add_pow_char, HahnSeries.coeff_add]
    _ = (((P : k⸨X⸩) ^ 3).coeff 0) := by
      rw [show (N ^ 3).coeff 0 = 0 by
        simpa [N] using coeff_zero_trunc_cube f, zero_add]
    _ = (P.coeff 0) ^ 3 := by
      have hpow : ((P : k⸨X⸩) ^ 3) = ((P ^ 3 : k⟦X⟧) : k⸨X⸩) :=
        (map_pow (HahnSeries.ofPowerSeries ℤ k) P 3).symm
      have hpowcoeff :
          (((P : k⸨X⸩) ^ 3).coeff (0 : ℤ)) =
            (((P ^ 3 : k⟦X⟧) : k⸨X⸩).coeff (0 : ℤ)) :=
        congrArg (fun z : k⸨X⸩ => z.coeff (0 : ℤ)) hpow
      calc
        (((P : k⸨X⸩) ^ 3).coeff (0 : ℤ)) =
            (((P ^ 3 : k⟦X⟧) : k⸨X⸩).coeff (0 : ℤ)) := hpowcoeff
        _ = PowerSeries.coeff 0 (P ^ 3) :=
          LaurentSeries.coeff_coe_powerSeries (P ^ 3) 0
        _ = (PowerSeries.coeff 0 P) ^ 3 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
            PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    _ = (f.coeff 0) ^ 3 := by
      have hP0' : PowerSeries.coeff 0 P = f.coeff 0 := by
        calc
          PowerSeries.coeff 0 P = ((P : k⸨X⸩).coeff (0 : ℤ)) := by
            symm
            simpa using (LaurentSeries.coeff_coe_powerSeries P 0)
          _ = f.coeff 0 := hP0
      exact congrArg (fun z : k => z ^ 3) hP0'

theorem residue_single_neg_one_mul {k : Type*} [Field k]
    (c : k) (f : k⸨X⸩) :
    residue (HahnSeries.single (-1) c * f) = c * logResidue f := by
  simp [residue, logResidue, HahnSeries.coeff_single_mul]

theorem derivative_coeff {k : Type*} [Field k]
    (f : k⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative k f).coeff n =
      (n + 1 : k) * f.coeff (n + 1) := by
  simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    zsmul_eq_mul]

theorem residue_derivative_zero {k : Type*} [Field k] (f : k⸨X⸩) :
    residue (LaurentSeries.derivative k f) = 0 := by
  simp [residue, derivative_coeff]

theorem derivative_C_zero {k : Type*} [Field k] (c : k) :
    LaurentSeries.derivative k (HahnSeries.C c : k⸨X⸩) = 0 := by
  ext n
  rw [derivative_coeff]
  by_cases h : n + 1 = 0
  · have hn : n = -1 := by omega
    subst n
    norm_num
  · simp [HahnSeries.C_apply, h]

theorem derivative_natCast_zero {k : Type*} [Field k] (n : Nat) :
    LaurentSeries.derivative k (n : k⸨X⸩) = 0 := by
  rw [← HahnSeries.single_zero_natCast]
  simpa [HahnSeries.C_apply] using derivative_C_zero (k := k) (n : k)

private theorem derivative_coe {k : Type*} [Field k] (p : k⟦X⟧) :
    LaurentSeries.derivative k (p : k⸨X⸩) =
      (PowerSeries.derivative k p : k⸨X⸩) := by
  ext i
  cases i with
  | ofNat n =>
      simp only [LaurentSeries.derivative_apply,
        LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right]
      norm_num
      rw [PowerSeries.coeff_coe, if_neg (by omega)]
      have habs : (n + 1 : ℤ).natAbs = n + 1 := by omega
      rw [habs]
      simp [PowerSeries.coeff_derivative, mul_comm]
  | negSucc n =>
      cases n with
      | zero => simp [PowerSeries.coeff_coe]
      | succ n =>
          rw [derivative_coeff]
          rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe,
            if_pos (by omega), if_pos (by omega)]
          simp

private theorem derivative_single_mul {k : Type*} [Field k]
    (n : ℤ) (f : k⸨X⸩) :
    LaurentSeries.derivative k (single n 1 * f) =
      single n 1 * LaurentSeries.derivative k f +
        single (n - 1) (n : k) * f := by
  ext j
  simp only [derivative_coeff, coeff_single_mul, coeff_add, one_mul]
  rw [show j + 1 - n = j - n + 1 by omega,
    show j - (n - 1) = j - n + 1 by omega]
  push_cast
  ring

theorem derivative_mul {k : Type*} [Field k]
    (f g : k⸨X⸩) :
    LaurentSeries.derivative k (f * g) =
      f * LaurentSeries.derivative k g +
        g * LaurentSeries.derivative k f := by
  let p := f.powerSeriesPart
  let q := g.powerSeriesPart
  have hf : single f.order 1 * (p : k⸨X⸩) = f :=
    f.single_order_mul_powerSeriesPart
  have hg : single g.order 1 * (q : k⸨X⸩) = g :=
    g.single_order_mul_powerSeriesPart
  have hfg : f * g =
      single (f.order + g.order) 1 * ((p * q : k⟦X⟧) : k⸨X⸩) := by
    conv_lhs => rw [← hf, ← hg]
    rw [map_mul]
    have hm : (single (f.order + g.order) (1 : k) : k⸨X⸩) =
        single f.order 1 * single g.order 1 := by simp
    rw [hm]
    ring
  rw [hfg, derivative_single_mul, derivative_coe,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  conv_rhs => rw [← hf, ← hg]
  rw [derivative_single_mul, derivative_single_mul,
    derivative_coe, derivative_coe]
  have h1 : single (f.order + g.order) (1 : k) =
      single f.order 1 * single g.order 1 := by simp
  have h2 : single (f.order + g.order - 1) (f.order + g.order : k) =
      single f.order 1 * single (g.order - 1) (g.order : k) +
        single g.order 1 * single (f.order - 1) (f.order : k) := by
    simp only [single_mul_single, one_mul]
    rw [show f.order + (g.order - 1) = f.order + g.order - 1 by omega,
      show g.order + (f.order - 1) = f.order + g.order - 1 by omega,
      ← HahnSeries.single_add]
    congr 1
    ring
  rw [Int.cast_add, h1, h2, map_mul]
  ring

theorem derivative_div {k : Type*} [Field k]
    (f g : k⸨X⸩) (hg : g ≠ 0) :
    LaurentSeries.derivative k (f / g) =
      (LaurentSeries.derivative k f -
        (f / g) * LaurentSeries.derivative k g) / g := by
  apply (eq_div_iff hg).2
  have h := derivative_mul (f / g) g
  rw [div_mul_cancel₀ _ hg] at h
  linear_combination -h

theorem derivative_cube_zero {k : Type*} [Field k] [CharP k 3]
    (f : k⸨X⸩) :
    LaurentSeries.derivative k (f ^ 3) = 0 := by
  rw [pow_three, derivative_mul, derivative_mul]
  have hthree : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have hthreeL : (3 : k⸨X⸩) = 0 := by
    exact CharP.cast_eq_zero k⸨X⸩ 3
  linear_combination hthreeL * (f * f * LaurentSeries.derivative k f)


theorem intCast_sq_eq_one_of_not_three_dvd
    {k : Type*} [Field k] [CharP k 3] (m : ℤ)
    (hm : ¬ (3 : ℤ) ∣ m) :
    (m : k) ^ 2 = 1 := by
  have hm0 : m % 3 ≠ 0 := by
    intro h
    apply hm
    exact Int.dvd_iff_emod_eq_zero.mpr h
  have hrange0 : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
  have hrange3 : m % 3 < 3 := Int.emod_lt_of_pos m (by norm_num)
  have hcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hcast : (m : k) = ((m % 3 : ℤ) : k) :=
    CharP.intCast_eq_intCast_mod k 3 (a := m)
  rcases hcases with h1 | h2
  · rw [hcast, h1]
    norm_num
  · rw [hcast, h2]
    have hcast2 : ((2 : ℤ) : k) = (2 : k) := by norm_num
    rw [hcast2]
    have htwo : (2 : k) = -1 := by
      have hthree : (3 : k) = 0 := CharP.cast_eq_zero k 3
      linear_combination hthree
    rw [htwo]
    ring

theorem cubic_phase_ne_zero {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m) (a : k) (ha : a ≠ 0)
    (C : k⸨X⸩) :
    HahnSeries.single (-m) a + C ^ 3 ≠ 0 := by
  intro hz
  by_cases hC : C = 0
  · subst C
    simp only [zero_pow (by decide : (3 : Nat) ≠ 0), add_zero] at hz
    have hzcoeff := congrArg (fun f : k⸨X⸩ => f.coeff (-m)) hz
    simpa [ha] using hzcoeff
  · have hEq : HahnSeries.single (-m) a = -(C ^ 3) :=
      eq_neg_of_add_eq_zero_left hz
    have hord := congrArg (fun f : k⸨X⸩ => f.order) hEq
    have hord' : -m = 3 * C.order := by
      simpa [HahnSeries.order_single ha, nsmul_eq_mul] using hord
    apply hm
    refine ⟨-C.order, ?_⟩
    omega



theorem coeff_cube_eq_zero_of_not_three_dvd
    {k : Type*} [Field k] [CharP k 3]
    (f : k⸨X⸩) (n : ℤ) (hn : ¬ (3 : ℤ) ∣ n) :
    (f ^ 3).coeff n = 0 := by
  have hder : LaurentSeries.derivative k (f ^ 3) = 0 :=
    derivative_cube_zero f
  have hc := congrArg (fun z : k⸨X⸩ => z.coeff (n - 1)) hder
  rw [derivative_coeff] at hc
  have hcast : (n : k) ≠ 0 := by
    intro h0
    apply hn
    exact (CharP.intCast_eq_zero_iff k 3 n).mp h0
  have hmul : (n : k) * (f ^ 3).coeff n = 0 := by
    simpa using hc
  exact (mul_eq_zero.mp hmul).resolve_left hcast

theorem coeff_zero_shift_cube
    {k : Type*} [Field k] [CharP k 3]
    (f : k⸨X⸩) (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m) (c : k) :
    (HahnSeries.single m c * f ^ 3).coeff 0 = 0 := by
  rw [HahnSeries.coeff_single_mul]
  have hneg : ¬ (3 : ℤ) ∣ -m := by
    intro h
    rcases h with ⟨q, hq⟩
    apply hm
    refine ⟨-q, ?_⟩
    omega
  have hc : (f ^ 3).coeff (0 - m) = 0 := by
    simpa using coeff_cube_eq_zero_of_not_three_dvd f (-m) hneg
  rw [hc, mul_zero]

end GL3LLC.LaurentSupport
