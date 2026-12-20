import GL3LLC.LocalWeilUnramified
import GL3LLC.LaurentResidueCharacter
import GL3LLC.CubicQuadraticGauss

/-!
# The Gaussian normalization line

The Fourier normalization uses the negative of the unnormalized quadratic sum
as its geometric Frobenius value. The Weil group convention specifies arithmetic
Frobenius lifts, so the unramified character is constructed with the inverse value.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open CubicResidueData ResidualCharThree LocalWeil

noncomputable section

variable (k : Type) [Field k] [Finite k] [CharP k 3]

/-- The geometric Frobenius value of the Fourier normalization line. -/
def gaussian : ℂ := by
  letI := Fintype.ofFinite k
  exact -(∑ x : k, absoluteTraceAddCharThree k standardPsi0 (x ^ 2))

theorem gaussian_psi_ne_one : absoluteTraceAddCharThree k standardPsi0 ≠ 1 := by
  letI := ZMod.algebra k 3
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 3) k 1
  intro h
  have h' : ZMod.stdAddChar (Algebra.trace (ZMod 3) k x) = 1 := DFunLike.congr_fun h x
  rw [hx, ← (ZMod.stdAddChar (N := 3)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at h'
  exact one_ne_zero h'

theorem gaussian_eq_G :
    letI := Fintype.ofFinite k
    gaussian k = -(Real.sqrt (Nat.card k : ℝ) : ℂ) *
      CubicQuadraticGauss.G k (absoluteTraceAddCharThree k standardPsi0) 1 := by
  letI := Fintype.ofFinite k
  have hpos : 0 < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos (α := k)
  have hn : (Real.sqrt (Fintype.card k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  rw [Nat.card_eq_fintype_card, CubicQuadraticGauss.G, neg_mul, ← mul_assoc, mul_inv_cancel₀ hn]
  simp [gaussian]

theorem gaussian_sq :
    letI := Fintype.ofFinite k
    gaussian k ^ 2 = finiteQuadraticChar k (-1) * (Nat.card k : ℂ) := by
  letI := Fintype.ofFinite k
  have hc : ringChar k ≠ 2 := by rw [ringChar.eq k 3]; decide
  rw [gaussian_eq_G, mul_pow, neg_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast, CubicQuadraticGauss.G_one_sq k hc _ (gaussian_psi_ne_one k), mul_comm]

theorem gaussian_fourth : gaussian k ^ 4 = (Nat.card k : ℂ) ^ 2 := by
  letI := Fintype.ofFinite k
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, gaussian_sq, mul_pow,
    finiteQuadraticChar_sq _ (neg_ne_zero.mpr one_ne_zero), one_mul]

theorem gaussian_ne_zero : gaussian k ≠ 0 := by
  intro h
  have he := gaussian_fourth k
  rw [h, zero_pow (by decide)] at he
  have hpos : 0 < Nat.card k := Nat.card_pos
  exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hpos.ne') he.symm

theorem gaussian_norm : ‖gaussian k‖ = Real.sqrt (Nat.card k : ℝ) := by
  have h := congrArg (fun x : ℂ => ‖x‖) (gaussian_fourth k)
  simp only [norm_pow, Complex.norm_natCast] at h
  apply (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [h, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]

/-- The unramified Gaussian line, specified on arithmetic lifts by the inverse
of its geometric Frobenius value. -/
def Q : W k⸨X⸩ →* ℂˣ :=
  (exists_unramified k⸨X⸩ (Units.mk0 (gaussian k) (gaussian_ne_zero k))⁻¹).choose

theorem Q_unramified : unramified k⸨X⸩ (Q k) :=
  (exists_unramified k⸨X⸩ (Units.mk0 (gaussian k) (gaussian_ne_zero k))⁻¹).choose_spec.1

variable (g : W k⸨X⸩) (hg : g ∈ frobeniusLifts k⸨X⸩)

include hg

theorem Q_arithmetic : (Q k g : ℂ) = (gaussian k)⁻¹ := by
  let z := Units.mk0 (gaussian k) (gaussian_ne_zero k)
  have hv : Q k g = z⁻¹ := (exists_unramified k⸨X⸩ z⁻¹).choose_spec.2 g hg
  rw [hv, Units.val_inv_eq_inv_val]
  rfl

theorem Q_geometric : (Q k g⁻¹ : ℂ) = gaussian k := by
  rw [map_inv, Units.val_inv_eq_inv_val, Q_arithmetic k g hg, inv_inv]

theorem Q_geometric_sq :
    letI := Fintype.ofFinite k
    (Q k g⁻¹ : ℂ) ^ 2 = finiteQuadraticChar k (-1) * (Nat.card k : ℂ) := by
  rw [Q_geometric k g hg, gaussian_sq]

theorem Q_geometric_fourth : (Q k g⁻¹ : ℂ) ^ 4 = (Nat.card k : ℂ) ^ 2 := by
  rw [Q_geometric k g hg, gaussian_fourth]

end

end GL3LLC.Fourier
