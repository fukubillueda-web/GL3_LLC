import GL3LLC.RegularClasses
import GL3LLC.VectorIntertwining

/-!
# Transport of irreducible classes by group isomorphisms

Pulling the action back along the inverse group isomorphism keeps the
vector space and transports all intertwiners. Matching subgroups and
weight sets then give an equivalence on regular classes.
-/

namespace GL3LLC.FiniteIrreducible

open CompactLineCriterion

noncomputable section

variable {G H : Type} [Group G] [Group H] (e : G ≃* H) (A : Irrep G)

/-- The same vector space with action transported to the second group. -/
def push : Irrep H where
  space := A.space
  rep := MonoidHom.comp A.rep e.symm.toMonoidHom
  irr := (VectorInduction.irreducible_quotient A.rep e.symm.toMonoidHom
    e.symm.surjective).mpr A.irr

@[simp] theorem push_apply (g : G) (v : A.space) :
    (push e A).rep (e g) v = A.rep g v := by
  change A.rep (e.symm (e g)) v = _
  rw [e.symm_apply_apply]

@[simp] theorem push_dim :
    Module.finrank ℂ (push e A).space = Module.finrank ℂ A.space := rfl

@[simp] theorem push_character (g : G) :
    (push e A).rep.character (e g) = A.rep.character g := by
  change A.rep.character (e.symm (e g)) = _
  rw [e.symm_apply_apply]

/-- Transport an intertwining isomorphism without changing its linear map. -/
def pushEquiv {A B : Irrep G} (i : Representation.Equiv A.rep B.rep) :
    Representation.Equiv (push e A).rep (push e B).rep :=
  Representation.Equiv.mk i.toLinearEquiv fun h => LinearMap.ext fun v =>
    i.toIntertwiningMap.isIntertwining _ _ (e.symm h) v

/-- Pushing first by an isomorphism and then by its inverse restores the action. -/
def pushSymmEquiv : Representation.Equiv (push e.symm (push e A)).rep A.rep :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ A.space) fun g =>
    LinearMap.ext fun v => push_apply e A g v

private def pushClass : Class G → Class H :=
  Quotient.lift (fun B : Irrep G => (push e B).cls)
    (fun _ _ ⟨i⟩ => (Irrep.cls_eq_iff _ _).mpr ⟨pushEquiv e i⟩)

private theorem pushClass_left (c : Class G) : pushClass e.symm (pushClass e c) = c := by
  obtain ⟨B,rfl⟩ := Irrep.cls_surjective c
  exact (Irrep.cls_eq_iff (push e.symm (push e B)) B).mpr ⟨pushSymmEquiv e B⟩

/-- Group isomorphisms induce bijections of irreducible isomorphism classes. -/
def classEquiv : Class G ≃ Class H where
  toFun := pushClass e
  invFun := pushClass e.symm
  left_inv := pushClass_left e
  right_inv := pushClass_left e.symm

@[simp] theorem classEquiv_cls : classEquiv e A.cls = (push e A).cls := rfl

@[simp] theorem classEquiv_symm : (classEquiv e).symm = classEquiv e.symm := rfl

@[simp] theorem classEquiv_dim (c : Class G) : (classEquiv e c).dim = c.dim := by
  obtain ⟨B,rfl⟩ := Irrep.cls_surjective c
  exact push_dim e B

@[simp] theorem classEquiv_character (c : Class G) (g : G) :
    (classEquiv e c).character (e g) = c.character g := by
  obtain ⟨B,rfl⟩ := Irrep.cls_surjective c
  exact push_character e B g

variable (U : Subgroup G) (V : Subgroup H) (eU : U ≃* V)
  (he : ∀ x : U, (eU x).val = e x.val)

include he in
theorem occurs_push_iff (χ : V →* ℂˣ) :
    Occurs (push e A).rep V χ ↔ Occurs A.rep U (χ.comp eU.toMonoidHom) := by
  constructor
  · rintro ⟨v,hv,hχ⟩
    refine ⟨v,hv,fun x => ?_⟩
    have h := hχ (eU x)
    rw [he, push_apply] at h
    exact h
  · rintro ⟨v,hv,hχ⟩
    refine ⟨v,hv,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := eU.surjective y
    rw [he, push_apply]
    exact hχ x

variable (S : Set (U →* ℂˣ)) (T : Set (V →* ℂˣ))
  (hS : ∀ χ : V →* ℂˣ, χ ∈ T ↔ χ.comp eU.toMonoidHom ∈ S)

include he hS in
theorem regular_push_iff :
    Regular V T (push e A).cls ↔ Regular U S A.cls := by
  rw [regular_cls_iff,regular_cls_iff]
  constructor
  · rintro ⟨χ,hχ,ho⟩
    exact ⟨_,(hS χ).mp hχ,(occurs_push_iff e A U V eU he χ).mp ho⟩
  · rintro ⟨χ,hχ,ho⟩
    let η := χ.comp eU.symm.toMonoidHom
    have hη : η.comp eU.toMonoidHom = χ := by
      apply MonoidHom.ext
      intro x
      simp [η]
    refine ⟨η,(hS η).mpr ?_,(occurs_push_iff e A U V eU he η).mpr ?_⟩
    · rwa [hη]
    · rwa [hη]

include he hS in
theorem regular_classEquiv_iff (c : Class G) :
    Regular V T (classEquiv e c) ↔ Regular U S c := by
  obtain ⟨B,rfl⟩ := Irrep.cls_surjective c
  exact regular_push_iff e B U V eU he S T hS

/-- The induced correspondence on classes containing the specified weights. -/
def regularEquiv :
    {c : Class G // Regular U S c} ≃ {c : Class H // Regular V T c} :=
  (classEquiv e).subtypeEquiv (fun c => (regular_classEquiv_iff e U V eU he S T hS c).symm)

@[simp] theorem regularEquiv_val (c : {c : Class G // Regular U S c}) :
    (regularEquiv e U V eU he S T hS c).val = classEquiv e c.val := rfl

@[simp] theorem regularEquiv_dim (c : {c : Class G // Regular U S c}) :
    (regularEquiv e U V eU he S T hS c).val.dim = c.val.dim :=
  classEquiv_dim e c.val

end
end GL3LLC.FiniteIrreducible
