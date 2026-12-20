import GL3LLC.LaurentSupport
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Laurent lifts to Witt coefficients

The Laurent derivative is a derivation over any commutative coefficient
ring, compatible with a change of coefficients. Teichmüller lifting
preserves supports, and a nonzero series over the residue field lifts to
a unit even in the Laurent ring over Witt vectors.
-/

open scoped LaurentSeries PowerSeries

namespace GL3LLC.WittLift

open HahnSeries

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

theorem derivative_coeff
    (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n =
      (n + 1 : R) * f.coeff (n + 1) := by
  simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    zsmul_eq_mul]

theorem derivative_C_zero (c : R) :
    LaurentSeries.derivative R (HahnSeries.C c : R⸨X⸩) = 0 := by
  ext n
  rw [derivative_coeff]
  by_cases h : n + 1 = 0
  · have hn : n = -1 := by omega
    subst n
    norm_num
  · simp [HahnSeries.C_apply, h]

theorem derivative_natCast_zero (n : Nat) :
    LaurentSeries.derivative R (n : R⸨X⸩) = 0 := by
  rw [← HahnSeries.single_zero_natCast, ← HahnSeries.C_apply, derivative_C_zero]

private theorem derivative_coe (p : R⟦X⟧) :
    LaurentSeries.derivative R (p : R⸨X⸩) =
      (PowerSeries.derivative R p : R⸨X⸩) := by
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

private theorem derivative_single_mul
    (n : ℤ) (f : R⸨X⸩) :
    LaurentSeries.derivative R (single n 1 * f) =
      single n 1 * LaurentSeries.derivative R f +
        single (n - 1) (n : R) * f := by
  ext j
  simp only [derivative_coeff, coeff_single_mul, coeff_add, one_mul]
  rw [show j + 1 - n = j - n + 1 by omega,
    show j - (n - 1) = j - n + 1 by omega]
  push_cast
  ring

private theorem shifted_mul (m n : ℤ) (x y : R⟦X⟧) :
    (single m 1 * (x : R⸨X⸩)) * (single n 1 * (y : R⸨X⸩)) =
      single (m + n) 1 * ((x * y : R⟦X⟧) : R⸨X⸩) := by
  rw [mul_mul_mul_comm, single_mul_single, one_mul, map_mul]

/-- The product rule follows by factoring out monomials, then using the
power series product rule on the two integral factors. -/
theorem derivative_mul
    (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) =
      f * LaurentSeries.derivative R g +
        g * LaurentSeries.derivative R f := by
  let p := f.powerSeriesPart
  let q := g.powerSeriesPart
  have hf : single f.order 1 * (p : R⸨X⸩) = f :=
    f.single_order_mul_powerSeriesPart
  have hg : single g.order 1 * (q : R⸨X⸩) = g :=
    g.single_order_mul_powerSeriesPart
  have hfg : f * g =
      single (f.order + g.order) 1 * ((p * q : R⟦X⟧) : R⸨X⸩) := by
    conv_lhs => rw [← hf, ← hg]
    exact shifted_mul _ _ _ _
  rw [hfg, derivative_single_mul, derivative_coe,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  conv_rhs => rw [← hf, ← hg]
  rw [derivative_single_mul, derivative_single_mul,
    derivative_coe, derivative_coe]
  have h1 : single (f.order + g.order) (1 : R) =
      single f.order 1 * single g.order 1 := by simp
  have h2 : single (f.order + g.order - 1) (f.order + g.order : R) =
      single f.order 1 * single (g.order - 1) (g.order : R) +
        single g.order 1 * single (f.order - 1) (f.order : R) := by
    simp only [single_mul_single, one_mul]
    rw [show f.order + (g.order - 1) = f.order + g.order - 1 by omega,
      show g.order + (f.order - 1) = f.order + g.order - 1 by omega,
      ← HahnSeries.single_add]
    congr 1
    ring
  rw [Int.cast_add, h1, h2, map_mul]
  ring

/-- Formal differentiation in the Laurent parameter. -/
def derivation (R : Type) [CommRing R] : Derivation R R⸨X⸩ R⸨X⸩ where
  toFun := LaurentSeries.derivative (V := R) R
  map_add' x y := map_add (LaurentSeries.derivative R) x y
  map_smul' c x := by
    change LaurentSeries.derivative R (algebraMap R R⸨X⸩ c * x) =
      c • LaurentSeries.derivative R x
    have hc : algebraMap R R⸨X⸩ c = HahnSeries.C c := by simp [RingHom.algebraMap_toAlgebra]
    rw [hc, C_apply, single_zero_mul_eq_smul]
    exact map_smul (LaurentSeries.derivative R) c x
  map_one_eq_zero' := by
    change LaurentSeries.derivative R (1 : R⸨X⸩) = 0
    simpa only [Nat.cast_one] using derivative_natCast_zero (R := R) 1
  leibniz' x y := derivative_mul x y

theorem derivation_apply (x : R⸨X⸩) : derivation R x = LaurentSeries.derivative R x := rfl

theorem derivation_coeff (x : R⸨X⸩) (n : ℤ) :
    (derivation R x).coeff n = (n + 1 : R) * x.coeff (n + 1) := derivative_coeff x n

@[simp] theorem deriv_residue_zero (x : R⸨X⸩) : (derivation R x).coeff (-1) = 0 := by
  rw [derivation_apply, derivative_coeff]
  simp

private theorem map_shifted (f : R →+* S) (n : ℤ) (x : R⟦X⟧) :
    (single n 1 * (x : R⸨X⸩)).map f = single n 1 * (PowerSeries.map f x : S⸨X⸩) := by
  ext i
  rw [HahnSeries.map_coeff, coeff_single_mul, coeff_single_mul, one_mul, one_mul,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · exact f.map_zero
  · exact (PowerSeries.coeff_map _ _ _).symm

private theorem map_product (f : R →+* S) (x y : R⸨X⸩) :
    (x * y).map f = x.map f * y.map f := by
  conv_lhs => rw [← x.single_order_mul_powerSeriesPart, ← y.single_order_mul_powerSeriesPart,
    shifted_mul, map_shifted, map_mul]
  conv_rhs => rw [← x.single_order_mul_powerSeriesPart, ← y.single_order_mul_powerSeriesPart,
    map_shifted, map_shifted, shifted_mul]

/-- Change coefficients by a ring homomorphism. -/
def map (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext i; simp
  map_one' := by
    ext i
    simp [HahnSeries.coeff_one]
  map_add' x y := by ext i; simp
  map_mul' := map_product f

@[simp] theorem map_coeff (f : R →+* S) (x : R⸨X⸩) (i : ℤ) :
    (map f x).coeff i = f (x.coeff i) := rfl

theorem map_derivative (f : R →+* S) (x : R⸨X⸩) :
    map f (LaurentSeries.derivative R x) = LaurentSeries.derivative S (map f x) := by
  ext i
  simp only [map_coeff, derivative_coeff, map_mul, map_add, map_intCast, map_one]

theorem map_derivation (f : R →+* S) (x : R⸨X⸩) :
    map f (derivation R x) = derivation S (map f x) := map_derivative f x

/-- A series in the first positive layer has a geometric inverse after
adding the constant one. The inverse has no negative terms. -/
theorem exists_inverse (x : R⸨X⸩) (hx : ∀ i : ℤ, i < 1 → x.coeff i = 0) :
    ∃ y : R⸨X⸩, (1 + x) * y = 1 ∧ ∀ i : ℤ, i < 0 → y.coeff i = 0 := by
  let p := PowerSeries.mk fun n => x.coeff n
  have hp : (p : R⸨X⸩) = x := by
    ext i
    rw [PowerSeries.coeff_coe]
    split
    · exact (hx i (by omega)).symm
    · rw [show PowerSeries.coeff i.natAbs p = x.coeff (i.natAbs : ℤ) from
        PowerSeries.coeff_mk _ _, Int.natAbs_of_nonneg (by omega)]
  have hu : IsUnit (1 + p) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one,
      show PowerSeries.constantCoeff p = 0 by simp [p, hx 0 (by decide)],
      add_zero]
    exact isUnit_one
  obtain ⟨q, hq⟩ := hu.exists_right_inv
  refine ⟨(q : R⸨X⸩), ?_, ?_⟩
  · simpa only [map_mul, map_add, map_one, hp] using congrArg (ofPowerSeries ℤ R) hq
  · intro i hi
    rw [PowerSeries.coeff_coe, if_pos hi]

variable {k : Type} [Field k]

/-- Reduction via the first Witt coordinate. -/
def red (k : Type) [Field k] : (WittVector 3 k)⸨X⸩ →+* k⸨X⸩ := map WittVector.constantCoeff

@[simp] theorem red_coeff (x : (WittVector 3 k)⸨X⸩) (i : ℤ) :
    (red k x).coeff i = (x.coeff i).coeff 0 := rfl

theorem red_derivative (x : (WittVector 3 k)⸨X⸩) :
    red k (LaurentSeries.derivative (WittVector 3 k) x) = LaurentSeries.derivative k (red k x) :=
  map_derivative _ x

theorem red_derivation (x : (WittVector 3 k)⸨X⸩) :
    red k (derivation (WittVector 3 k) x) = derivation k (red k x) :=
  map_derivation _ x

/-- Teichmüller lift of each coefficient, preserving the Laurent support. -/
def lift (x : k⸨X⸩) : (WittVector 3 k)⸨X⸩ :=
  x.map (⟨WittVector.teichmuller 3, WittVector.teichmuller_zero 3⟩ : ZeroHom k (WittVector 3 k))

theorem lift_coeff (x : k⸨X⸩) (i : ℤ) :
    (lift x).coeff i = WittVector.teichmuller 3 (x.coeff i) := rfl

@[simp] theorem red_lift (x : k⸨X⸩) : red k (lift x) = x := by
  ext i
  rfl

@[simp] theorem lift_coeff_zero (x : k⸨X⸩) (i : ℤ) :
    (lift x).coeff i = 0 ↔ x.coeff i = 0 := by
  rw [lift_coeff]
  constructor
  · intro h
    simpa using congrArg (fun y : WittVector 3 k => y.coeff 0) h
  · intro h
    rw [h, WittVector.teichmuller_zero]

@[simp] theorem lift_support (x : k⸨X⸩) : (lift x).support = x.support := by
  ext i
  exact (lift_coeff_zero x i).not

@[simp] theorem lift_zero : lift (0 : k⸨X⸩) = 0 := by
  ext1
  funext i
  rw [coeff_zero, lift_coeff_zero, coeff_zero]

@[simp] theorem lift_order (x : k⸨X⸩) : (lift x).order = x.order := by
  by_cases hx : x = 0
  · rw [hx, lift_zero]
    simp
  have hl : lift x ≠ 0 := by
    intro h
    apply hx
    rw [← red_lift x, h, map_zero]
  apply le_antisymm
  · exact order_le_of_coeff_ne_zero ((lift_coeff_zero x _).not.mpr (coeff_order_eq_zero.not.mpr hx))
  · exact order_le_of_coeff_ne_zero ((lift_coeff_zero x _).not.mp (coeff_order_eq_zero.not.mpr hl))

/-- The lifted leading coefficient is a unit because Teichmüller lifting
is multiplicative. Factoring out its Laurent monomial leaves a power series
with invertible constant term. -/
theorem lift_isUnit (x : k⸨X⸩) (hx : x ≠ 0) : IsUnit (lift x) := by
  have hp : IsUnit (lift x).powerSeriesPart := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, lift_order, lift_coeff]
    exact (isUnit_iff_ne_zero.mpr (coeff_order_eq_zero.not.mpr hx)).map (WittVector.teichmuller 3)
  have hm : IsUnit (single (lift x).order (1 : WittVector 3 k)) := by
    apply isUnit_iff_exists_inv.mpr
    exact ⟨single (-(lift x).order) 1, by simp⟩
  simpa only [LaurentSeries.single_order_mul_powerSeriesPart] using
    hm.mul (hp.map (ofPowerSeries ℤ (WittVector 3 k)))

theorem exists_unit_lift (x : k⸨X⸩ˣ) :
    ∃ X Y : (WittVector 3 k)⸨X⸩, red k X = (x : k⸨X⸩) ∧ X * Y = 1 := by
  obtain ⟨y, hy⟩ := (lift_isUnit _ x.ne_zero).exists_right_inv
  exact ⟨lift (x : k⸨X⸩), y, red_lift _, hy⟩

end

end GL3LLC.WittLift
