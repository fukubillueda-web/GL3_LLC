import GL3LLC.MonomialInduction
import GL3LLC.MonomialIrreducibility

/-!
# Irreducibility of cubic induction

In the point basis for induction, the base vector generates every basis
vector under translation. Its coordinate functional transforms by the same
stabilizer character and its translates recover all coordinates.
-/

namespace GL3LLC.MonomialInduction.Frame

open scoped Classical

variable {G H X : Type} [Group G] [Group H] [Fintype X] [MulAction G X]
  (D : Frame G H X) (χ : H →* ℂˣ)

/-- Each coordinate moves with its coset and picks up the stabilizer factor. -/
theorem coord_rep_smul (g : G) (y : X) (w : D.rep χ) :
    (D.basis χ).coord (g • y) ((D.rep χ).ρ g w) =
      (χ (D.cocycle g y) : ℂ) * (D.basis χ).coord y w := by
  have h : ((D.basis χ).coord (g • y)).comp ((D.rep χ).ρ g) =
      (χ (D.cocycle g y) : ℂ) • (D.basis χ).coord y := by
    apply (D.basis χ).ext
    intro z
    by_cases hz : z = y
    · subst z
      simp [Module.Basis.coord_apply]
    · have hgz : g • z ≠ g • y := (MulAction.injective g).ne hz
      simp [Module.Basis.coord_apply, hgz, hz]
  exact DFunLike.congr_fun h w

/-- The coefficient of the base coset. -/
noncomputable def baseCoord : D.rep χ →ₗ[ℂ] ℂ :=
  (D.basis χ).coord D.x

@[simp]
theorem baseCoord_basis (y : X) :
    D.baseCoord χ (D.basis χ y) = if y = D.x then 1 else 0 :=
  (D.basis χ).repr_self_apply y D.x

@[simp]
theorem baseCoord_rep_i (h : H) (w : D.rep χ) :
    D.baseCoord χ ((D.rep χ).ρ (D.i h) w) = (χ h : ℂ) * D.baseCoord χ w := by
  simpa only [baseCoord, D.i_smul_x, D.cocycle_i_x] using D.coord_rep_smul χ (D.i h) D.x w

/-- A normalized stabilizer eigenfunctional supported on the base coset. -/
theorem exists_base_functional :
    ∃ f : D.rep χ →ₗ[ℂ] ℂ, f (D.basis χ D.x) = 1 ∧
      (∀ y, y ≠ D.x → f (D.basis χ y) = 0) ∧
      ∀ h w, f ((D.rep χ).ρ (D.i h) w) = (χ h : ℂ) * f w := by
  exact ⟨D.baseCoord χ, by simp, fun y hy => by simp [hy], D.baseCoord_rep_i χ⟩

/-- Translating back by a representative recovers its original coordinate. -/
theorem baseCoord_rep_inv_s (y : X) (w : D.rep χ) :
    D.baseCoord χ ((D.rep χ).ρ (D.s y)⁻¹ w) = (D.basis χ).coord y w := by
  have h := D.coord_rep_smul χ (D.s y) D.x ((D.rep χ).ρ (D.s y)⁻¹ w)
  rw [D.hs, D.cocycle_s_x, map_one, Units.val_one, one_mul, ← Module.End.mul_apply,
    ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
  exact h.symm

/-- In degree three an inducing character that does not extend to the
ambient group gives an irreducible representation on the coset model. -/
theorem irreducible_of_no_extension (hcard : Fintype.card X = 3)
    (hne : ∀ ψ : G →* ℂˣ, ψ.comp D.i ≠ χ)
    (U : Submodule ℂ (D.rep χ)) (hU : ∀ g w, w ∈ U → (D.rep χ).ρ g w ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  refine MonomialIrreducibility.irreducible_of_no_extension (D.rep χ).ρ D.i χ
    (D.basis χ D.x) (D.baseCoord χ) ((D.finrank_rep χ).trans hcard)
    ?_ (D.baseCoord_rep_i χ) ?_ ?_ hne U hU
  · intro h
    simp
  · intro p hp
    by_contra! h
    apply hp
    apply (D.basis χ).ext
    intro y
    simpa [D.hs] using h (D.s y)
  · intro z hz
    by_contra! h
    apply hz
    apply (D.basis χ).ext_elem
    intro y
    simpa only [D.baseCoord_rep_inv_s, Module.Basis.coord_apply, map_zero,
      Finsupp.zero_apply] using h (D.s y)⁻¹

end GL3LLC.MonomialInduction.Frame
