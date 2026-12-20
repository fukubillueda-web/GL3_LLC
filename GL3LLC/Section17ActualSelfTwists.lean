import GL3LLC.Section17IwahoriFixedVector
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Actual representation self-twists are invariant under determinant twisting

A self-twist is an actual Mathlib representation equivalence from `rho`
to `rho ⊗ (eta⁻¹ ∘ det)`. Twisting both sides transports the same linear
equivalence. The determinant twists commute and cancel, so their self-twist
sets are equal, also after restricting to characters trivial on all units.
No finiteness of these sets or classical representation theorem is assumed.
-/

namespace GL3LLC.Section17ActualSelfTwists

open LanglandsFirstMainLemma
open Section17IwahoriFixedVector

noncomputable section

variable {F V W : Type*} [Field F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

@[simp]
theorem inverseDeterminantTwist_one
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V) :
    inverseDeterminantTwist rho (1 : ContinuousQuasiChar F) = rho := by
  ext g v
  simp [inverseDeterminantTwist_apply]

/-- Composition of actual determinant twists corresponds to multiplication
of their continuous characters. -/
theorem inverseDeterminantTwist_mul
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi eta : ContinuousQuasiChar F) :
    inverseDeterminantTwist (inverseDeterminantTwist rho chi) eta =
      inverseDeterminantTwist rho (chi * eta) := by
  ext g v
  simp [inverseDeterminantTwist_apply, smul_smul, mul_comm]

theorem inverseDeterminantTwist_commute
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi eta : ContinuousQuasiChar F) :
    inverseDeterminantTwist (inverseDeterminantTwist rho chi) eta =
      inverseDeterminantTwist (inverseDeterminantTwist rho eta) chi := by
  rw [inverseDeterminantTwist_mul, inverseDeterminantTwist_mul]
  exact congrArg (fun theta : ContinuousQuasiChar F => inverseDeterminantTwist rho theta)
    (mul_comm chi eta)

@[simp]
theorem inverseDeterminantTwist_cancel
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi : ContinuousQuasiChar F) :
    inverseDeterminantTwist (inverseDeterminantTwist rho chi) chi⁻¹ = rho := by
  rw [inverseDeterminantTwist_mul, mul_inv_cancel, inverseDeterminantTwist_one]

@[simp]
theorem inverseDeterminantTwist_cancel_left
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi : ContinuousQuasiChar F) :
    inverseDeterminantTwist (inverseDeterminantTwist rho chi⁻¹) chi = rho := by
  rw [inverseDeterminantTwist_mul, inv_mul_cancel, inverseDeterminantTwist_one]

/-- The original linear equivalence intertwines the two equally twisted
representations, because it commutes with complex scalar multiplication. -/
def inverseDeterminantTwistEquiv
    {rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V}
    {sigma : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) W}
    (chi : ContinuousQuasiChar F) (e : Representation.Equiv rho sigma) :
    Representation.Equiv (inverseDeterminantTwist rho chi)
      (inverseDeterminantTwist sigma chi) where
  __ := e.toLinearEquiv
  isIntertwining' g := by
    ext v
    change e.toLinearEquiv (inverseDeterminantTwist rho chi g v) =
      inverseDeterminantTwist sigma chi g (e.toLinearEquiv v)
    simp only [inverseDeterminantTwist_apply, map_smul]
    exact congrArg (fun w => (chi (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ • w)
      (Representation.IntertwiningMap.isIntertwining rho sigma e.toIntertwiningMap g v)

@[simp]
theorem inverseDeterminantTwistEquiv_apply
    {rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V}
    {sigma : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) W}
    (chi : ContinuousQuasiChar F) (e : Representation.Equiv rho sigma) (v : V) :
    inverseDeterminantTwistEquiv chi e v = e v := rfl

theorem nonempty_equiv_inverseDeterminantTwist_iff
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (sigma : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) W)
    (chi : ContinuousQuasiChar F) :
    Nonempty (Representation.Equiv (inverseDeterminantTwist rho chi)
      (inverseDeterminantTwist sigma chi)) ↔ Nonempty (Representation.Equiv rho sigma) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨by simpa only [inverseDeterminantTwist_cancel]
      using inverseDeterminantTwistEquiv chi⁻¹ e⟩
  · rintro ⟨e⟩
    exact ⟨inverseDeterminantTwistEquiv chi e⟩

/-- Our orientation is `rho ≃ rho ⊗ (eta⁻¹ ∘ det)`, with the equivalence
being a genuine complex-linear, group-equivariant bijection. -/
def IsSelfTwist
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (eta : ContinuousQuasiChar F) : Prop :=
  Nonempty (Representation.Equiv rho (inverseDeterminantTwist rho eta))

/-- Every continuous character is a self-twist before twisting exactly when
it is a self-twist afterwards. No irreducibility assumption is needed. -/
theorem isSelfTwist_inverseDeterminantTwist_iff
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi eta : ContinuousQuasiChar F) :
    IsSelfTwist (inverseDeterminantTwist rho chi) eta ↔ IsSelfTwist rho eta := by
  unfold IsSelfTwist
  rw [inverseDeterminantTwist_commute rho chi eta]
  exact nonempty_equiv_inverseDeterminantTwist_iff rho
    (inverseDeterminantTwist rho eta) chi

def selfTwistingCharacters
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V) :
    Set (ContinuousQuasiChar F) := {eta | IsSelfTwist rho eta}

theorem selfTwistingCharacters_inverseDeterminantTwist
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi : ContinuousQuasiChar F) :
    selfTwistingCharacters (inverseDeterminantTwist rho chi) =
      selfTwistingCharacters rho := by
  ext eta
  exact isSelfTwist_inverseDeterminantTwist_iff rho chi eta

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- The actual self-twist set restricted to characters trivial on `O_Fˣ`. -/
def unramifiedSelfTwistingCharacters
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V) :
    Set (ContinuousQuasiChar F) :=
  {eta | QuasiCharTrivialOnUnitFiltration F eta 0 ∧ IsSelfTwist rho eta}

theorem unramifiedSelfTwistingCharacters_inverseDeterminantTwist
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi : ContinuousQuasiChar F) :
    unramifiedSelfTwistingCharacters (inverseDeterminantTwist rho chi) =
      unramifiedSelfTwistingCharacters rho := by
  ext eta
  exact and_congr_right (fun _ => isSelfTwist_inverseDeterminantTwist_iff rho chi eta)

/-- This equivalence is the identity on the underlying continuous characters. -/
def unramifiedSelfTwistingCharactersEquiv
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi : ContinuousQuasiChar F) :
    unramifiedSelfTwistingCharacters (inverseDeterminantTwist rho chi) ≃
      unramifiedSelfTwistingCharacters rho :=
  Equiv.setCongr (unramifiedSelfTwistingCharacters_inverseDeterminantTwist rho chi)

/-- The number of unramified self-twists. As usual for `Nat.card`, this is
zero for an infinite set; no finiteness theorem is asserted here. -/
def unramifiedSelfTwistNumber
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V) : ℕ :=
  Nat.card (unramifiedSelfTwistingCharacters rho)

theorem unramifiedSelfTwistNumber_inverseDeterminantTwist
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi : ContinuousQuasiChar F) :
    unramifiedSelfTwistNumber (inverseDeterminantTwist rho chi) =
      unramifiedSelfTwistNumber rho :=
  Nat.card_congr (unramifiedSelfTwistingCharactersEquiv rho chi)

end

end GL3LLC.Section17ActualSelfTwists
