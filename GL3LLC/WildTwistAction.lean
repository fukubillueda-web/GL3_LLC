import GL3LLC.InvariantWildTwist

/-!
# The action on self-twists of a normal subgroup

Conjugation of the invertible intertwiner realizes pullback by inverse
conjugation on the character. This defines a left action. Both the normal
subgroup and the kernel of the ambient representation act trivially.
-/

namespace GL3LLC.SelfTwist

open CategoryTheory MonomialInduction FiniteGaloisRepresentations

variable {G P : Type} [Group G] [Group P]
  (j : P →* G) (hinj : Function.Injective j) (hj : j.range.Normal)
  (V : FDRep ℂ G)

local notation "U" => resRep j V

/-- Pull arguments back by inverse conjugation along the given inclusion. -/
private noncomputable def back (g : G) : P ≃* P :=
  letI : j.range.Normal := hj
  let e := MonoidHom.ofInjective hinj
  (e.trans (MulAut.conjNormal g⁻¹)).trans e.symm

private theorem back_apply (g : G) (p : P) :
    j (back j hinj hj g p) = g⁻¹ * j p * g := by
  letI : j.range.Normal := hj
  let e := MonoidHom.ofInjective hinj
  change (e (e.symm (MulAut.conjNormal g⁻¹ (e p)))).val = _
  rw [MulEquiv.apply_symm_apply, MulAut.conjNormal_apply, inv_inv]
  rfl

local notation "C" => (Representation.linHom V.ρ V.ρ : Representation ℂ G (Module.End ℂ V))

private theorem transported_eigen (g : G) (χ : X U) (p : P) :
    C (j p) (C g (A U χ)) = (χ.val (back j hinj hj g p) : ℂ) • C g (A U χ) := by
  let T : Module.End ℂ V := A U χ
  have he (q : P) : C (j q) T = (χ.val q : ℂ) • T := by
    change V.ρ (j q) * T * V.ρ (j q)⁻¹ = _
    rw [← map_inv j]
    exact conjugate_A U χ q
  have h : j p * g = g * j (back j hinj hj g p) := by
    rw [back_apply, ← mul_assoc, mul_inv_cancel_left]
  rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply, he, map_smul]

private noncomputable def move (g : G) (χ : X U) : X U := by
  let μ := χ.val.comp (back j hinj hj g).toMonoidHom
  let B : Module.End ℂ V := C g (A U χ)
  have hu : IsUnit B :=
    ((V.ρ.toHomUnits g).isUnit.mul (isUnit_A U χ)).mul (V.ρ.toHomUnits g⁻¹).isUnit
  refine ⟨μ, ?_⟩
  change Nonempty (U ≅ twist U μ)
  apply Nonempty.map Iso.symm
  let e := LinearEquiv.ofBijective B ((Module.End.isUnit_iff B).mp hu)
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun p => ?_)⟩
  ext : 1
  change B * ((μ p : ℂ) • V.ρ (j p)) = V.ρ (j p) * B
  have he : V.ρ (j p) * B * V.ρ (j p)⁻¹ = (μ p : ℂ) • B :=
    transported_eigen j hinj hj V g χ p
  rw [mul_smul_comm, ← smul_mul_assoc, ← he, mul_assoc, ← map_mul, inv_mul_cancel,
    map_one, mul_one]

private theorem move_apply (g : G) (χ : X U) (p : P) :
    (move j hinj hj V g χ).val p = χ.val (back j hinj hj g p) := rfl

private theorem move_one (χ : X U) : move j hinj hj V 1 χ = χ := by
  refine Subtype.ext (MonoidHom.ext fun p => ?_)
  rw [move_apply]
  exact congrArg χ.val (hinj (by rw [back_apply, inv_one, one_mul, mul_one]))

private theorem move_mul (g h : G) (χ : X U) :
    move j hinj hj V (g*h) χ = move j hinj hj V g (move j hinj hj V h χ) := by
  refine Subtype.ext (MonoidHom.ext fun p => ?_)
  rw [move_apply, move_apply, move_apply]
  apply congrArg χ.val
  apply hinj
  simp only [back_apply, mul_inv_rev, mul_assoc]

/-- The ambient group acts on the self-twists of the restriction by
pullback along inverse conjugation. -/
noncomputable def conjugationAction : G →* MulAut (X U) where
  toFun g :=
    { toFun := move j hinj hj V g
      invFun := move j hinj hj V g⁻¹
      left_inv := fun χ => by rw [← move_mul, inv_mul_cancel, move_one]
      right_inv := fun χ => by rw [← move_mul, mul_inv_cancel, move_one]
      map_mul' := fun χ η => Subtype.ext (MonoidHom.ext fun _ => rfl) }
  map_one' := MulEquiv.ext (move_one j hinj hj V)
  map_mul' g h := MulEquiv.ext (move_mul j hinj hj V g h)

/-- If `q` is the conjugate of `p`, the translated character on `q`
recovers the original value on `p`. -/
theorem conjugationAction_apply (g : G) (χ : X U) (p q : P)
    (he : j q = g * j p * g⁻¹) : (conjugationAction j hinj hj V g χ).val q = χ.val p := by
  rw [show conjugationAction j hinj hj V g χ = move j hinj hj V g χ from rfl, move_apply]
  apply congrArg χ.val
  apply hinj
  rw [back_apply, he, mul_assoc _ _ g, inv_mul_cancel_right, inv_mul_cancel_left]

/-- Conjugating the intertwiner realizes the action on its character. -/
theorem conjugationAction_eigen (g : G) (χ : X U) (p : P) :
    C (j p) (C g (A U χ)) =
      ((conjugationAction j hinj hj V g χ).val p : ℂ) • C g (A U χ) :=
  transported_eigen j hinj hj V g χ p

/-- Elements of the representation kernel act trivially on self-twists. -/
theorem conjugationAction_trivial (hd : Module.finrank ℂ V = 3) (g : G) (hg : V.ρ g = 1) :
    conjugationAction j hinj hj V g = 1 := by
  letI := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ V by omega)
  refine MulEquiv.ext fun χ => Subtype.ext (MonoidHom.ext fun p => Units.ext ?_)
  have hinv : V.ρ g⁻¹ = 1 := by
    have h := map_mul V.ρ g g⁻¹
    rwa [mul_inv_cancel, map_one, hg, one_mul, eq_comm] at h
  let T : Module.End ℂ V := A U χ
  have ht : IsUnit T := isUnit_A U χ
  have hc : C g T = T := by
    change V.ρ g * T * V.ρ g⁻¹ = T
    rw [hg, hinv, mul_one, one_mul]
  have he := conjugationAction_eigen j hinj hj V g χ p
  rw [hc] at he
  apply smul_left_injective ℂ ht.ne_zero
  refine he.symm.trans ?_
  change V.ρ (j p) * T * V.ρ (j p)⁻¹ = (χ.val p : ℂ) • T
  rw [← map_inv j]
  exact conjugate_A U χ p

/-- Inner conjugation fixes characters of the normal subgroup. -/
theorem conjugationAction_inner (p : P) : conjugationAction j hinj hj V (j p) = 1 := by
  refine MulEquiv.ext fun χ => Subtype.ext (MonoidHom.ext fun q => ?_)
  rw [MulAut.one_apply, conjugationAction_apply j hinj hj V _ χ (p⁻¹*q*p) q
    (by rw [map_mul, map_mul, map_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]),
    map_mul, map_mul, map_inv, mul_comm _ (χ.val p), ← mul_assoc, mul_inv_cancel, one_mul]

end GL3LLC.SelfTwist
