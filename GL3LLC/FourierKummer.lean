import GL3LLC.FourierLegendre
import GL3LLC.FourierGamma

/-!
# Kummer factors for the cubic Legendre transform

Symmetry of the norm conic gives symmetry of the quadratic norm symbol.
Its multiplicativity in the radicand then lets us combine the two Kummer
factors before removing the square from the Legendre calculation.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.QuadraticNormCharacterProperties

open ClassicalQuadraticNormCharacter

/-- Swapping the two parameters of a norm conic. If the second coordinate
vanishes, the new radicand is a square and we use a difference of squares. -/
theorem norm_conic_swap {F : Type*} [Field F] (h₂ : (2 : F) ≠ 0)
    {a b : F} (hb : b ≠ 0) (h : ∃ x y : F, b = x ^ 2 - a * y ^ 2) :
    ∃ x y : F, a = x ^ 2 - b * y ^ 2 := by
  obtain ⟨x, y, h⟩ := h
  by_cases hy : y = 0
  · have hb' : b = x ^ 2 := by simpa [hy] using h
    have hx : x ≠ 0 := by
      intro he
      exact hb (by simp [hb', he])
    refine ⟨(a + 1) / 2, (a - 1) / (2 * x), ?_⟩
    rw [hb']
    field_simp
    ring
  · refine ⟨x / y, 1 / y, ?_⟩
    rw [h]
    field_simp
    ring

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (h : ringChar (ResidueField F) ≠ 2)

theorem quadraticNormCharacter_symm (a b : Fˣ) :
    quadraticNormCharacter F h a b = quadraticNormCharacter F h b a := by
  have hu : IsUnit (2 : ringOfIntegers F) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
    change residueMap F (2 : ringOfIntegers F) ≠ 0
    rw [map_ofNat]
    exact Ring.two_ne_zero h
  have h₂ : (2 : F) ≠ 0 := by
    simpa only [map_ofNat] using (hu.map (algebraMap (ringOfIntegers F) F)).ne_zero
  have he : quadraticNormCharacter F h a b = 1 ↔ quadraticNormCharacter F h b a = 1 := by
    rw [quadraticNormCharacter_norm_iff, quadraticNormCharacter_norm_iff]
    exact ⟨norm_conic_swap h₂ b.ne_zero, norm_conic_swap h₂ a.ne_zero⟩
  have sign (x y : Fˣ) : quadraticNormCharacter F h x y = 1 ∨
      quadraticNormCharacter F h x y = -1 :=
    Units.sq_eq_sq_iff_eq_or_eq_neg.mp (by
      rw [quadraticNormCharacter_sq, one_pow])
  by_cases hab : quadraticNormCharacter F h a b = 1
  · rw [hab, he.mp hab]
  · rw [(sign a b).resolve_left hab, (sign b a).resolve_left (mt he.mpr hab)]

theorem quadraticNormCharacter_mul (a b : Fˣ) :
    quadraticNormCharacter F h (a * b) =
      quadraticNormCharacter F h a * quadraticNormCharacter F h b := by
  apply ContinuousMonoidHom.ext
  intro x
  rw [ContinuousMonoidHom.mul_apply, quadraticNormCharacter_symm F h (a * b) x, map_mul,
    quadraticNormCharacter_symm F h x a, quadraticNormCharacter_symm F h x b]

end GL3LLC.QuadraticNormCharacterProperties

namespace GL3LLC.Fourier

open WittPolar HahnSeries ClassicalQuadraticNormCharacter QuadraticNormCharacterProperties

variable {k : Type} [Field k] [Finite k] [CharP k 3]

local notation "δ" => LaurentSeries.derivative (V := k) k

theorem legendre_nonzero (m : ℕ) (c : kˣ) (T B : k⸨X⸩)
    (hp : ¬ 3 ∣ m) (hT : ord k⸨X⸩ T = 3) (hdT : ord k⸨X⸩ (δ T) = 3)
    (hprod : B * T = criticalB m c) :
    B ≠ 0 ∧ -1 / 2 * (δ (T⁻¹) / δ (criticalB m c)) ≠ 0 ∧
      single 1 1 * δ T / (2 * T) ≠ 0 := by
  have hB : B ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ criticalB_ne_zero m c)
  have h₂ : (2 : k⸨X⸩) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq _ 3]; decide)
  refine ⟨hB, mul_ne_zero (div_ne_zero (neg_ne_zero.mpr one_ne_zero) h₂)
    (div_ne_zero (legendre_d_log T hT hdT).2 (legendre_b_log m c hp).2), ?_⟩
  exact (ord_ne_top_iff _).mp (by rw [legendre_square_order T hT hdT]; simp)

/-- Multiplying the Kummer character of the inducing datum by the
square-completion character leaves the logarithmic derivative class. -/
theorem legendre_kummer (m : ℕ) (c : kˣ) (T B : k⸨X⸩)
    (hp : ¬ 3 ∣ m) (hT : ord k⸨X⸩ T = 3) (hprod : B * T = criticalB m c)
    (h : ringChar (ResidueField k⸨X⸩) ≠ 2) (hB : B ≠ 0)
    (hdc : -1 / 2 * (δ (T⁻¹) / δ (criticalB m c)) ≠ 0)
    (hq : single 1 1 * δ T / (2 * T) ≠ 0) :
    kummer m hp B hB *
      quadraticNormCharacter k⸨X⸩ h (Units.mk0 (-1 / 2 * (δ (T⁻¹) / δ (criticalB m c))) hdc) =
    quadraticNormCharacter k⸨X⸩ h (Units.mk0 (single 1 1 * δ T / (2 * T)) hq) := by
  have ht : T ≠ 0 := (ord_ne_top_iff _).mp (by rw [hT]; simp)
  obtain ⟨he, hs⟩ := legendre_square m c T B hp hT hprod
  rw [kummer, ← quadraticNormCharacter_mul]
  apply quadraticNormCharacter_eq_of_mul_sq _ _ _ _ T⁻¹ (inv_ne_zero ht)
  exact he.trans hs

end GL3LLC.Fourier
