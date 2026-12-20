import GL3LLC.ClassicalLocalConverse
import GL3LLC.UnramifiedSelfTwists

/-!
# Isomorphism classes in rank three

The automorphic space retains its underlying complex vector space and
the Weil space retains its smooth finite-dimensional action. On both
sides the number of unramified self-twists descends to the quotient by
actual isomorphisms of representations.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open CategoryTheory GodementJacquet Section17Supercuspidal Section17ActualSelfTwists LocalWeil

/-- A supercuspidal complex representation of GL₃(F). -/
structure Auto (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  space : Type
  [add : AddCommGroup space]
  [modul : Module ℂ space]
  rep : Representation ℂ (Group3 F) space
  superc : IsSupercuspidal rep

attribute [instance] Auto.add Auto.modul

/-- An irreducible smooth Weil representation of dimension three. -/
structure Weil (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  rep : FDRep ℂ (W F)
  dim : Module.finrank ℂ rep = 3
  sm : smooth F rep
  irr : LocalWeil.Irreducible F rep

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

instance Auto.setoid : Setoid (Auto F) where
  r A B := Nonempty (Representation.Equiv A.rep B.rep)
  iseqv := {
    refl := fun A => ⟨Representation.Equiv.refl A.rep⟩
    symm := fun ⟨i⟩ => ⟨i.symm⟩
    trans := fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩ }

instance Weil.setoid : Setoid (Weil F) where
  r A B := Nonempty (A.rep ≅ B.rep)
  iseqv := {
    refl := fun A => ⟨Iso.refl A.rep⟩
    symm := fun ⟨i⟩ => ⟨i.symm⟩
    trans := fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩ }

/-- The set of supercuspidal isomorphism classes. -/
abbrev AutoClass (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := Quotient (Auto.setoid (F := F))

/-- The set of irreducible three-dimensional Weil isomorphism classes. -/
abbrev WeilClass (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := Quotient (Weil.setoid (F := F))

def Auto.cls (A : Auto F) : AutoClass F := Quotient.mk _ A

def Weil.cls (A : Weil F) : WeilClass F := Quotient.mk _ A

theorem Auto.cls_eq_iff (A B : Auto F) :
    A.cls = B.cls ↔ Nonempty (Representation.Equiv A.rep B.rep) :=
  Quotient.eq

theorem Weil.cls_eq_iff (A B : Weil F) : A.cls = B.cls ↔ Nonempty (A.rep ≅ B.rep) :=
  Quotient.eq

theorem Auto.cls_surjective : Function.Surjective (Auto.cls (F := F)) :=
  Quotient.mk_surjective

theorem Weil.cls_surjective : Function.Surjective (Weil.cls (F := F)) :=
  Quotient.mk_surjective

/-- Transport of a self-twist uses the same field character on both sides. -/
theorem Auto.twists_eq (A B : Auto F) (i : Representation.Equiv A.rep B.rep) :
    unramifiedSelfTwistingCharacters A.rep = unramifiedSelfTwistingCharacters B.rep := by
  ext η
  constructor
  · rintro ⟨hu, ⟨j⟩⟩
    exact ⟨hu, ⟨(i.symm.trans j).trans (inverseDeterminantTwistEquiv η i)⟩⟩
  · rintro ⟨hu, ⟨j⟩⟩
    exact ⟨hu, ⟨(i.trans j).trans (inverseDeterminantTwistEquiv η i.symm)⟩⟩

theorem Auto.number_eq (A B : Auto F) (i : Representation.Equiv A.rep B.rep) :
    unramifiedSelfTwistNumber A.rep = unramifiedSelfTwistNumber B.rep := by
  rw [unramifiedSelfTwistNumber, unramifiedSelfTwistNumber, A.twists_eq B i]

theorem Weil.number_eq (A B : Weil F) (i : A.rep ≅ B.rep) :
    Nat.card (unramifiedTwists F A.rep) = Nat.card (unramifiedTwists F B.rep) := by
  rw [unramifiedTwists_iso F _ _ i]

/-- Number of unramified self-twists of the supercuspidal class. -/
noncomputable def AutoClass.number : AutoClass F → ℕ :=
  Quotient.lift (fun A : Auto F => unramifiedSelfTwistNumber A.rep)
    (fun A B ⟨i⟩ => A.number_eq B i)

/-- Number of unramified self-twists of the Weil class. -/
noncomputable def WeilClass.number : WeilClass F → ℕ :=
  Quotient.lift (fun A : Weil F => Nat.card (unramifiedTwists F A.rep))
    (fun A B ⟨i⟩ => A.number_eq B i)

@[simp] theorem Auto.number_cls (A : Auto F) :
    A.cls.number = unramifiedSelfTwistNumber A.rep := rfl

@[simp] theorem Weil.number_cls (A : Weil F) :
    A.cls.number = Nat.card (unramifiedTwists F A.rep) := rfl

end GL3LLC.RankThree
