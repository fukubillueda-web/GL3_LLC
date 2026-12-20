import GL3LLC.RankThreeClasses

/-!
# Twists of rank-three representations and their isomorphism classes

Use the determinant twist on the automorphic side and the reciprocity
lift on the Weil side. Both preserve the number of unramified self-twists
and act invertibly on the corresponding isomorphism classes.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open CategoryTheory LocalWeil Section17ActualSelfTwists

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The determinant twist on the same underlying complex vector space. -/
def Auto.twist (A : Auto F) (ν : ContinuousQuasiChar F) : Auto F where
  space := A.space
  rep := GodementJacquet.twist F A.rep ν
  superc := GodementJacquet.supercuspidal_twist F A.rep A.superc
    (canonicalLocalQuasiCharData F ν)

/-- Twisting by the character obtained from local reciprocity. -/
def Weil.twist (A : Weil F) (ν : ContinuousQuasiChar F) : Weil F where
  rep := MonomialInduction.twist A.rep (lift F ν)
  dim := A.dim
  sm := smooth_twist F A.rep ν A.sm
  irr := CubicWeil.irreducible_twist F A.rep (lift F ν) A.irr

def AutoClass.twist (a : AutoClass F) (ν : ContinuousQuasiChar F) : AutoClass F :=
  Quotient.map (fun A : Auto F => A.twist ν)
    (by rintro _ _ ⟨e⟩; exact ⟨inverseDeterminantTwistEquiv ν⁻¹ e⟩) a

def WeilClass.twist (a : WeilClass F) (ν : ContinuousQuasiChar F) : WeilClass F :=
  Quotient.map (fun A : Weil F => A.twist ν)
    (by rintro _ _ ⟨i⟩; exact ⟨MonomialInduction.twistCongr i (lift F ν)⟩) a

@[simp] theorem Auto.cls_twist (A : Auto F) (ν : ContinuousQuasiChar F) :
    (A.twist ν).cls = A.cls.twist ν := rfl

@[simp] theorem Weil.cls_twist (A : Weil F) (ν : ContinuousQuasiChar F) :
    (A.twist ν).cls = A.cls.twist ν := rfl

namespace AutoClass

theorem twist_twist (a : AutoClass F) (ν η : ContinuousQuasiChar F) :
    (a.twist ν).twist η = a.twist (ν * η) := by
  obtain ⟨A, rfl⟩ := Auto.cls_surjective a
  rw [← Auto.cls_twist, ← Auto.cls_twist, ← Auto.cls_twist, Auto.cls_eq_iff]
  change Nonempty (Representation.Equiv
    (GodementJacquet.twist F (GodementJacquet.twist F A.rep ν) η)
    (GodementJacquet.twist F A.rep (ν * η)))
  rw [GodementJacquet.twist_twist]
  exact ⟨Representation.Equiv.refl _⟩

@[simp] theorem twist_one (a : AutoClass F) : a.twist 1 = a := by
  obtain ⟨A, rfl⟩ := Auto.cls_surjective a
  rw [← Auto.cls_twist, Auto.cls_eq_iff]
  change Nonempty (Representation.Equiv (GodementJacquet.twist F A.rep 1) A.rep)
  rw [GodementJacquet.twist, show (1 : ContinuousQuasiChar F)⁻¹ = 1 by ext; simp,
    inverseDeterminantTwist_one]
  exact ⟨Representation.Equiv.refl _⟩

@[simp] theorem number_twist (a : AutoClass F) (ν : ContinuousQuasiChar F) :
    (a.twist ν).number = a.number := by
  obtain ⟨A, rfl⟩ := Auto.cls_surjective a
  rw [← Auto.cls_twist, Auto.number_cls, Auto.number_cls]
  exact unramifiedSelfTwistNumber_inverseDeterminantTwist A.rep ν⁻¹

@[simp] theorem twist_cancel (a : AutoClass F) (ν : ContinuousQuasiChar F) :
    (a.twist ν).twist ν⁻¹ = a := by
  rw [twist_twist, mul_inv_cancel, twist_one]

@[simp] theorem twist_cancel_left (a : AutoClass F) (ν : ContinuousQuasiChar F) :
    (a.twist ν⁻¹).twist ν = a := by
  rw [twist_twist, inv_mul_cancel, twist_one]

theorem twist_inj (ν : ContinuousQuasiChar F) :
    Function.Injective (fun a : AutoClass F => a.twist ν) := by
  apply Function.LeftInverse.injective (g := fun a : AutoClass F => a.twist ν⁻¹)
  exact fun a => twist_cancel a ν

end AutoClass

namespace WeilClass

theorem twist_twist (a : WeilClass F) (ν η : ContinuousQuasiChar F) :
    (a.twist ν).twist η = a.twist (ν * η) := by
  obtain ⟨A, rfl⟩ := Weil.cls_surjective a
  rw [← Weil.cls_twist, ← Weil.cls_twist, ← Weil.cls_twist, Weil.cls_eq_iff]
  change Nonempty (MonomialInduction.twist (MonomialInduction.twist A.rep (lift F ν))
    (lift F η) ≅ MonomialInduction.twist A.rep (lift F (ν * η)))
  rw [MonomialInduction.twist_twist, lift_mul]
  exact ⟨Iso.refl _⟩

@[simp] theorem twist_one (a : WeilClass F) : a.twist 1 = a := by
  obtain ⟨A, rfl⟩ := Weil.cls_surjective a
  rw [← Weil.cls_twist, Weil.cls_eq_iff]
  change Nonempty (MonomialInduction.twist A.rep (lift F 1) ≅ A.rep)
  rw [lift_one, MonomialInduction.twist_one]
  exact ⟨Iso.refl _⟩

@[simp] theorem number_twist (a : WeilClass F) (ν : ContinuousQuasiChar F) :
    (a.twist ν).number = a.number := by
  obtain ⟨A, rfl⟩ := Weil.cls_surjective a
  rw [← Weil.cls_twist, Weil.number_cls, Weil.number_cls]
  change Nat.card (unramifiedTwists F (MonomialInduction.twist A.rep (lift F ν))) = _
  rw [unramifiedTwists_twist]

@[simp] theorem twist_cancel (a : WeilClass F) (ν : ContinuousQuasiChar F) :
    (a.twist ν).twist ν⁻¹ = a := by
  rw [twist_twist, mul_inv_cancel, twist_one]

@[simp] theorem twist_cancel_left (a : WeilClass F) (ν : ContinuousQuasiChar F) :
    (a.twist ν⁻¹).twist ν = a := by
  rw [twist_twist, inv_mul_cancel, twist_one]

theorem twist_inj (ν : ContinuousQuasiChar F) :
    Function.Injective (fun a : WeilClass F => a.twist ν) := by
  apply Function.LeftInverse.injective (g := fun a : WeilClass F => a.twist ν⁻¹)
  exact fun a => twist_cancel a ν

end WeilClass

end

end GL3LLC.RankThree
