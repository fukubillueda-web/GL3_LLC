import GL3LLC.CubicInductionDeterminant

/-!
# Induction of a character in a coset basis

A finite transitive action with a chosen base point models the left cosets
of its stabilizer. A section gives coordinates for induction even when the
groups are infinite. The determinant separates into the permutation sign
and the character evaluated on the factors of the group transfer.
-/

namespace GL3LLC.MonomialInduction

open FiniteGaloisRepresentations CubicInductionConstant
open scoped Classical

noncomputable section

/-- The image of `i` is the stabilizer of `x`, and `s` chooses representatives
of the left cosets, with the identity representing the base point. -/
structure Frame (G H X : Type) [Group G] [Group H] [Fintype X] [MulAction G X] where
  i : H →* G
  inj : Function.Injective i
  x : X
  stab : ∀ g : G, g • x = x ↔ ∃ t : H, i t = g
  s : X → G
  hs : ∀ y : X, s y • x = y
  hs0 : s x = 1

namespace Frame

variable {G H X : Type} [Group G] [Group H] [Fintype X] [MulAction G X]
  (D : Frame G H X)

@[simp]
theorem i_smul_x (t : H) : D.i t • D.x = D.x :=
  (D.stab _).mpr ⟨t, rfl⟩

private theorem exists_factor (g : G) (y : X) :
    ∃ t : H, D.i t = (D.s (g • y))⁻¹ * g * D.s y := by
  apply (D.stab _).mp
  rw [mul_smul, D.hs, mul_smul, inv_smul_eq_iff, D.hs]

/-- The stabilizer coordinate of `g * s y` in the coset indexed by `g • y`. -/
def cocycle (g : G) (y : X) : H :=
  (D.exists_factor g y).choose

theorem i_cocycle (g : G) (y : X) :
    D.i (D.cocycle g y) = (D.s (g • y))⁻¹ * g * D.s y :=
  (D.exists_factor g y).choose_spec

theorem s_mul_i_cocycle (g : G) (y : X) :
    D.s (g • y) * D.i (D.cocycle g y) = g * D.s y := by
  rw [D.i_cocycle, mul_assoc, mul_inv_cancel_left]

@[simp]
theorem cocycle_one (y : X) : D.cocycle 1 y = 1 := by
  apply D.inj
  simp [D.i_cocycle]

@[simp]
theorem cocycle_i_x (t : H) : D.cocycle (D.i t) D.x = t := by
  apply D.inj
  simp [D.i_cocycle, D.hs0]

@[simp]
theorem cocycle_s_x (y : X) : D.cocycle (D.s y) D.x = 1 := by
  apply D.inj
  simp [D.i_cocycle, D.hs, D.hs0]

theorem cocycle_mul (g k : G) (y : X) :
    D.cocycle (g * k) y = D.cocycle g (k • y) * D.cocycle k y := by
  apply D.inj
  simp only [D.i_cocycle, map_mul, mul_smul, mul_assoc, mul_inv_cancel_left]

variable (χ : H →* ℂˣ)

/-- Translation on the coset basis, with the stabilizer acting by `χ`. -/
def rep (D : Frame G H X) (χ : H →* ℂˣ) : FDRep ℂ G :=
  let b := Pi.basisFun ℂ X
  FDRep.of (V := X → ℂ)
    { toFun := fun g => b.constr ℂ fun y => (χ (D.cocycle g y) : ℂ) • b (g • y)
      map_one' := by
        apply b.ext
        intro y
        simp
      map_mul' := by
        intro g k
        apply b.ext
        intro y
        simp only [Module.End.mul_apply, Module.Basis.constr_basis, map_smul,
          D.cocycle_mul, map_mul, Units.val_mul, mul_smul]
        exact smul_comm _ _ _ }

/-- The point basis of the induced representation. -/
def basis (D : Frame G H X) (χ : H →* ℂˣ) : Module.Basis X ℂ (D.rep χ) :=
  Pi.basisFun ℂ X

@[simp]
theorem rep_basis (g : G) (y : X) :
    (D.rep χ).ρ g (D.basis χ y) = (χ (D.cocycle g y) : ℂ) • D.basis χ (g • y) :=
  (Pi.basisFun ℂ X).constr_basis ℂ (fun z =>
    (χ (D.cocycle g z) : ℂ) • Pi.basisFun ℂ X (g • z)) y

@[simp]
theorem finrank_rep : Module.finrank ℂ (D.rep χ) = Fintype.card X :=
  Module.finrank_eq_card_basis (D.basis χ)

/-- Determinant of induction of a character, before passing from group
transfer to the field inclusion by local reciprocity. -/
theorem determinantCharacter_rep (g : G) :
    determinantCharacter (D.rep χ) g =
      permutationSign G X g * ∏ y, χ (D.cocycle g y) := by
  apply Units.ext
  let b := D.basis χ
  let f := (D.rep χ).ρ g
  let c := fun y => (χ (D.cocycle g y) : ℂ)
  have hb : f ∘ b = fun y => c y • (b ∘ MulAction.toPermHom G X g) y := by
    funext y
    exact D.rep_basis χ g y
  have h := b.det_comp f b
  rw [hb, AlternatingMap.map_smul_univ, AlternatingMap.map_perm, b.det_self,
    Units.smul_def, zsmul_eq_mul, mul_one, smul_eq_mul, mul_comm, mul_one] at h
  rw [Units.val_mul, Units.coe_prod]
  exact h.symm

end Frame

end

end GL3LLC.MonomialInduction
