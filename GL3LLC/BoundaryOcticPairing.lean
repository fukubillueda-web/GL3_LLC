import GL3LLC.BoundaryOcticPlane
import GL3LLC.BoundaryRootPairing

/-!
# The invariant pairing on the boundary octic plane

Galois conjugation changes the normalizing coefficient by the fourth
power of the same factor that scales the digits. The normalized pairing
is therefore invariant, since its values satisfy the prime-field equation.
On a basis of the leading plane this gives determinant one.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryOcticPairing

open BoundaryOcticPlane BoundaryTameSplittingCompletion2 BoundaryTameDescent
open BoundaryResidueRootPlane BoundaryResidueAction

section Algebra

variable {K : Type} [Field K]

private theorem fixed_cube {k : Type} [Field k] [Algebra k K]
    (σ : K ≃ₐ[k] K) {x : K} (h : x^3 = x) : σ x = x := by
  by_cases hx : x = 0
  · simp [hx]
  have hs : x^2 = (1:K)^2 := by
    apply mul_right_cancel₀ hx
    rw [one_pow, one_mul, ← pow_succ]
    exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he <;> simp [he]

private theorem scaled_pairing {k : Type} [Field k] [Algebra k K]
    (σ : K ≃ₐ[k] K) (r B a b : K) (hr : r ≠ 0) (hB : σ B * r^4 = B) :
    boundaryRootPairing B (σ a * r) (σ b * r) = σ (boundaryRootPairing B a b) := by
  unfold boundaryRootPairing
  rw [map_div₀, map_sub, map_mul, map_mul, map_pow, map_pow,
    show (σ a*r)^3 * (σ b*r) - σ a*r * (σ b*r)^3 =
      ((σ a)^3 * σ b - σ a * (σ b)^3) * r^4 by ring]
  nth_rw 1 [← hB]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hr)

variable [CharP K 3] [Algebra (ZMod 3) K] {W : Submodule (ZMod 3) K}
  (B : K) (hB : B ≠ 0) (b : Module.Basis (Fin 2) (ZMod 3) W)

omit [CharP K 3] in
include hB in
/-- In a basis the two squares differ, so the numerator is nonzero. -/
theorem pairing_basis_ne_zero : boundaryRootPairing B (b 0).val (b 1).val ≠ 0 := by
  have hn (i : Fin 2) : (b i).val ≠ 0 := fun h => b.ne_zero i (Subtype.ext h)
  have hs : (b 0).val^2 ≠ (b 1).val^2 := by
    intro he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · exact (by decide : (0 : Fin 2) ≠ 1) (b.injective (Subtype.ext he))
    · have he' : b 0 = -b 1 := Subtype.ext he
      have hh := congrArg (b.coord 0) he'
      simp [Module.Basis.coord_apply] at hh
  unfold boundaryRootPairing
  apply div_ne_zero _ hB
  convert mul_ne_zero (mul_ne_zero (hn 0) (hn 1)) (sub_ne_zero.mpr hs) using 1
  ring

local notation "ι" => algebraMap (ZMod 3) K

private theorem pairing_expansion (x y a d : K) (p q r t : ZMod 3)
    (hx : x = ι p * a + ι q * d) (hy : y = ι r * a + ι t * d) :
    boundaryRootPairing B x y = ι (p*t-r*q) * boundaryRootPairing B a d := by
  have hp (u : ZMod 3) : (ι u)^3 = ι u := by rw [← map_pow, ZMod.pow_card]
  unfold boundaryRootPairing
  rw [hx, hy, add_pow_char _ _ 3, add_pow_char _ _ 3, map_sub, map_mul, map_mul]
  simp only [mul_pow, hp]
  ring

include hB b in
theorem det_of_pairing (L : Module.End (ZMod 3) W)
    (h : ∀ a d : W, boundaryRootPairing B (L a).val (L d).val =
      boundaryRootPairing B a.val d.val) : LinearMap.det L = 1 := by
  have he (x : W) :
      x.val = ι (b.repr x 0) * (b 0).val + ι (b.repr x 1) * (b 1).val := by
    have hh := congrArg Subtype.val (b.sum_repr x)
    rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
      Algebra.smul_def, Algebra.smul_def] at hh
    exact hh.symm
  have ht := pairing_expansion B _ _ _ _ _ _ _ _ (he (L (b 0))) (he (L (b 1)))
  rw [h] at ht
  apply (ι).injective
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, map_one]
  simp only [LinearMap.toMatrix_apply]
  apply mul_right_cancel₀ (pairing_basis_ne_zero B hB b)
  rw [one_mul]
  exact ht.symm

end Algebra

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [CharP (ResidueField F) 3]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ) : ℤ) : WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ) : ℤ) : WithTop ℤ))
  [Polynomial.IsSplittingField F T (integralBoundaryOctic s N)]
  (ℓ : T) (hℓ : ord T ℓ = (((ramificationIndex F T * m / 4 : ℕ) : ℤ) : WithTop ℤ))
  [Module.Finite F T] (g : Gal(T/F))

local notation "S₀" => scaledS F T m N s hN hs ℓ hℓ
local notation "B₀" => scaledB F T m N s hN hs ℓ hℓ

theorem scale_fourth : action F T g B₀ * (scaleFactor F T m ℓ hℓ g)^4 = B₀ := by
  have hℓ₀ : ℓ ≠ 0 := (ord_ne_top_iff T).mp (by rw [hℓ]; exact WithTop.coe_ne_top)
  have hg : g ℓ ≠ 0 := (map_ne_zero_iff g g.injective).mpr hℓ₀
  unfold scaledB scaleFactor reduce
  rw [action_residue, ← map_pow, ← map_mul]
  apply congrArg (residueMap T)
  apply Subtype.ext
  change g (algebraMap F T N * ℓ^4) * (ℓ / g ℓ)^4 = algebraMap F T N * ℓ^4
  rw [map_mul, g.commutes, map_pow]
  field_simp

variable [CharP (ResidueField T) 3]
local notation "V" => boundaryRootModule S₀ B₀
local notation "L" => planeAction F T m N s hN hs ℓ hℓ g

theorem pairing_invariant (a b : V) :
    boundaryRootPairing B₀ (L a).val (L b).val = boundaryRootPairing B₀ a.val b.val := by
  letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
  rw [planeAction_apply, planeAction_apply,
    scaled_pairing _ _ _ _ _ (scaleFactor_ne_zero F T m ℓ hℓ g)
      (scale_fourth F T m N s hN hs ℓ hℓ g)]
  exact fixed_cube _ (boundaryRootPairing_cube_eq_self (scaledB_ne_zero F T m N s hN hs ℓ hℓ)
    ((mem_boundaryRootModule _ _ _).mp a.property) ((mem_boundaryRootModule _ _ _).mp b.property))

theorem planeAction_det : LinearMap.det L = 1 := by
  letI : Algebra (ZMod 3) (ResidueField T) := ZMod.algebra _ 3
  let b := Module.finBasisOfFinrankEq (ZMod 3) V
    (BoundaryOcticPlane.finrank F T m N s hN hs ℓ hℓ)
  exact det_of_pairing B₀ (scaledB_ne_zero F T m N s hN hs ℓ hℓ) b L
    (pairing_invariant F T m N s hN hs ℓ hℓ g)

end GL3LLC.BoundaryOcticPairing
