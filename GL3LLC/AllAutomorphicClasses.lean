import GL3LLC.RankThreeMatching

/-!
# Smooth irreducible representations of GL₃ and their classes

Admissibility is finite dimensionality of the fixed spaces of the
positive principal congruence subgroups. It is recorded as a predicate
on representations and descends to their isomorphism classes. The
supercuspidal classes embed with image exactly the cuspidal classes.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open GodementJacquet Section17Supercuspidal Section17DeterminantDepth
open Section17IwahoriFixedVector Section17ActualSelfTwists

noncomputable section

structure Irr (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  space : Type
  [add : AddCommGroup space]
  [modul : Module ℂ space]
  rep : Representation ℂ (Group3 F) space
  smooth : IsSmooth rep
  irr : Representation.IsIrreducible rep

attribute [instance] Irr.add Irr.modul

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

instance Irr.setoid : Setoid (Irr F) where
  r A B := Nonempty (Representation.Equiv A.rep B.rep)
  iseqv := {
    refl := fun A => ⟨Representation.Equiv.refl A.rep⟩
    symm := fun ⟨i⟩ => ⟨i.symm⟩
    trans := fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩ }

/-- Isomorphism classes of smooth irreducible representations. -/
abbrev IrrClass (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := Quotient (Irr.setoid (F := F))

def Irr.cls (A : Irr F) : IrrClass F := Quotient.mk _ A

theorem Irr.cls_eq_iff (A B : Irr F) :
    A.cls = B.cls ↔ Nonempty (Representation.Equiv A.rep B.rep) := Quotient.eq

theorem Irr.cls_surjective : Function.Surjective (Irr.cls (F := F)) := Quotient.mk_surjective

private theorem intertwine {A B : Irr F} (e : Representation.Equiv A.rep B.rep)
    (g : Group3 F) (v : A.space) :
    e.toLinearEquiv (A.rep g v) = B.rep g (e.toLinearEquiv v) :=
  Representation.IntertwiningMap.isIntertwining A.rep B.rep e.toIntertwiningMap g v

/-- Vectors fixed by every matrix of the form 1 + X with entries of X
in the d-th power of the maximal ideal. -/
def Irr.fixed (A : Irr F) (d : ℕ) (hd : 0 < d) : Submodule ℂ A.space where
  carrier := {v | ∀ (X : Mat F) (hX : HasEntryDepth F (d : ℤ) X),
    A.rep (oneAddGL F hd X hX) v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {x y} hx hy X hX => by rw [map_add, hx X hX, hy X hX]
  smul_mem' := fun c x hx X hX => by rw [map_smul, hx X hX]

def Irr.Admissible (A : Irr F) : Prop :=
  ∀ (d : ℕ) (hd : 0 < d), FiniteDimensional ℂ (A.fixed d hd)

theorem Irr.admissible_iso {A B : Irr F} (e : Representation.Equiv A.rep B.rep)
    (h : A.Admissible) : B.Admissible := by
  intro d hd
  letI := h d hd
  have hfix : ∀ v ∈ B.fixed d hd, e.symm.toLinearEquiv v ∈ A.fixed d hd := by
    intro v hv X hX
    rw [← intertwine (A := B) (B := A) e.symm, hv X hX]
  apply FiniteDimensional.of_injective (e.symm.toLinearEquiv.toLinearMap.restrict hfix)
  intro v w hvw
  exact Subtype.ext (e.symm.toLinearEquiv.injective (congrArg Subtype.val hvw))

def IrrClass.Admissible (a : IrrClass F) : Prop :=
  Quotient.lift (s := Irr.setoid (F := F)) Irr.Admissible
    (fun A B ⟨e⟩ => propext ⟨Irr.admissible_iso (A := A) (B := B) e,
      Irr.admissible_iso (A := B) (B := A) e.symm⟩) a

theorem Irr.admissible_cls (A : Irr F) : A.cls.Admissible ↔ A.Admissible := Iff.rfl

/-- The central character, expressed by the action of actual scalar matrices. -/
def Irr.Scalar (A : Irr F) (ω : ContinuousQuasiChar F) : Prop :=
  ∀ (t : Fˣ) (v : A.space), A.rep (Units.map (algebraMap F (Mat F)).toMonoidHom t) v =
    (ω t : ℂ) • v

theorem Irr.scalar_iso {A B : Irr F} (e : Representation.Equiv A.rep B.rep)
    {ω : ContinuousQuasiChar F} (h : A.Scalar ω) : B.Scalar ω := by
  intro t v
  obtain ⟨w, rfl⟩ := e.toLinearEquiv.surjective v
  rw [← intertwine (A := A) (B := B) e, h t, map_smul]

def IrrClass.Scalar (a : IrrClass F) (ω : ContinuousQuasiChar F) : Prop :=
  Quotient.lift (s := Irr.setoid (F := F)) (fun A => A.Scalar ω)
    (fun A B ⟨e⟩ => propext ⟨Irr.scalar_iso (A := A) (B := B) e,
      Irr.scalar_iso (A := B) (B := A) e.symm⟩) a

theorem Irr.scalar_cls (A : Irr F) (ω : ContinuousQuasiChar F) :
    A.cls.Scalar ω ↔ A.Scalar ω := Iff.rfl

/-- Transport the span of the relations for each maximal unipotent radical. -/
private theorem relations_top {A B : Irr F} (e : Representation.Equiv A.rep B.rep)
    {r : ℕ} (h : unipotentCoinvariantRelations A.rep r = ⊤) :
    unipotentCoinvariantRelations B.rep r = ⊤ := by
  have hle : (unipotentCoinvariantRelations A.rep r).map e.toLinearEquiv.toLinearMap ≤
      unipotentCoinvariantRelations B.rep r := by
    rw [Submodule.map_le_iff_le_comap, unipotentCoinvariantRelations, Submodule.span_le]
    rintro _ ⟨g, hg, v, rfl⟩
    apply Submodule.subset_span
    refine ⟨g, hg, e.toLinearEquiv v, ?_⟩
    exact (map_sub e.toLinearEquiv _ _).trans
      (congrArg (· - e.toLinearEquiv v) (intertwine (A := A) (B := B) e g v))
  rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective] at hle
  exact top_unique hle

theorem Irr.cuspidal_iso {A B : Irr F} (e : Representation.Equiv A.rep B.rep)
    (h : IsCuspidal A.rep) : IsCuspidal B.rep :=
  ⟨relations_top (A := A) (B := B) e h.1, relations_top (A := A) (B := B) e h.2⟩

def IrrClass.Cuspidal (a : IrrClass F) : Prop :=
  Quotient.lift (s := Irr.setoid (F := F)) (fun A => IsCuspidal A.rep)
    (fun A B ⟨e⟩ => propext ⟨Irr.cuspidal_iso (A := A) (B := B) e,
      Irr.cuspidal_iso (A := B) (B := A) e.symm⟩) a

theorem Irr.cuspidal_cls (A : Irr F) : A.cls.Cuspidal ↔ IsCuspidal A.rep := Iff.rfl

def Irr.twist (A : Irr F) (ν : ContinuousQuasiChar F) : Irr F where
  space := A.space
  rep := GodementJacquet.twist F A.rep ν
  smooth := isSmooth_inverseDeterminantTwist_of_trivial A.rep ν⁻¹ A.smooth _
    (canonicalLocalQuasiCharData F ν⁻¹).isConductor.trivial
  irr := (isIrreducible_inverseDeterminantTwist_iff A.rep ν⁻¹).mpr A.irr

def IrrClass.twist (a : IrrClass F) (ν : ContinuousQuasiChar F) : IrrClass F :=
  Quotient.map (fun A : Irr F => A.twist ν)
    (by rintro _ _ ⟨e⟩; exact ⟨inverseDeterminantTwistEquiv ν⁻¹ e⟩) a

@[simp] theorem Irr.cls_twist (A : Irr F) (ν : ContinuousQuasiChar F) :
    (A.twist ν).cls = A.cls.twist ν := rfl

namespace IrrClass

theorem twist_twist (a : IrrClass F) (ν η : ContinuousQuasiChar F) :
    (a.twist ν).twist η = a.twist (ν * η) := by
  obtain ⟨A, rfl⟩ := Irr.cls_surjective a
  rw [← Irr.cls_twist, ← Irr.cls_twist, ← Irr.cls_twist, Irr.cls_eq_iff]
  change Nonempty (Representation.Equiv
    (GodementJacquet.twist F (GodementJacquet.twist F A.rep ν) η)
    (GodementJacquet.twist F A.rep (ν * η)))
  rw [GodementJacquet.twist_twist]
  exact ⟨Representation.Equiv.refl _⟩

@[simp] theorem twist_one (a : IrrClass F) : a.twist 1 = a := by
  obtain ⟨A, rfl⟩ := Irr.cls_surjective a
  rw [← Irr.cls_twist, Irr.cls_eq_iff]
  change Nonempty (Representation.Equiv (GodementJacquet.twist F A.rep 1) A.rep)
  rw [GodementJacquet.twist, show (1 : ContinuousQuasiChar F)⁻¹ = 1 by ext; simp,
    inverseDeterminantTwist_one]
  exact ⟨Representation.Equiv.refl _⟩

@[simp] theorem twist_cancel (a : IrrClass F) (ν : ContinuousQuasiChar F) :
    (a.twist ν).twist ν⁻¹ = a := by
  rw [twist_twist, mul_inv_cancel, twist_one]

@[simp] theorem twist_cancel_left (a : IrrClass F) (ν : ContinuousQuasiChar F) :
    (a.twist ν⁻¹).twist ν = a := by
  rw [twist_twist, inv_mul_cancel, twist_one]

theorem twist_inj (ν : ContinuousQuasiChar F) :
    Function.Injective (fun a : IrrClass F => a.twist ν) :=
  Function.LeftInverse.injective (g := fun a : IrrClass F => a.twist ν⁻¹)
    (fun a => twist_cancel a ν)

@[simp] theorem cuspidal_twist (a : IrrClass F) (ν : ContinuousQuasiChar F) :
    (a.twist ν).Cuspidal ↔ a.Cuspidal := by
  obtain ⟨A, rfl⟩ := Irr.cls_surjective a
  exact isCuspidal_inverseDeterminantTwist_iff A.rep ν⁻¹

theorem scalar_twist {a : IrrClass F} {ω : ContinuousQuasiChar F}
    (h : a.Scalar ω) (ν : ContinuousQuasiChar F) :
    (a.twist ν).Scalar (ω * ν ^ 3) := by
  obtain ⟨A, rfl⟩ := Irr.cls_surjective a
  change A.Scalar ω at h
  change (A.twist ν).Scalar _
  unfold Irr.twist Irr.Scalar
  dsimp only
  intro t v
  have hd : Matrix.GeneralLinearGroup.det (Units.map (algebraMap F (Mat F)).toMonoidHom t) =
      t ^ 3 := by
    apply Units.ext
    change Matrix.det (algebraMap F (Mat F) (t : F)) = ↑(t ^ 3)
    simp [Algebra.algebraMap_eq_smul_one]
  rw [twist_apply, hd, h t, map_pow, smul_smul, mul_comm]
  simp [pow_succ]

end IrrClass

/-- Forget the vanishing of the two Jacquet modules. -/
def Irr.ofSuper (A : RankThree.Auto F) : Irr F where
  space := A.space
  rep := A.rep
  smooth := A.superc.smooth
  irr := A.superc.irreducible

/-- The inclusion of supercuspidal classes among smooth irreducible classes. -/
def ofSuper : RankThree.AutoClass F ↪ IrrClass F where
  toFun := Quotient.map Irr.ofSuper (fun _ _ h => h)
  inj' := by
    intro a b h
    obtain ⟨A, rfl⟩ := RankThree.Auto.cls_surjective a
    obtain ⟨B, rfl⟩ := RankThree.Auto.cls_surjective b
    exact (A.cls_eq_iff B).mpr (((Irr.ofSuper A).cls_eq_iff (Irr.ofSuper B)).mp h)

@[simp] theorem ofSuper_cls (A : RankThree.Auto F) :
    ofSuper A.cls = (Irr.ofSuper A).cls := rfl

@[simp] theorem ofSuper_twist (a : RankThree.AutoClass F) (ν : ContinuousQuasiChar F) :
    ofSuper (a.twist ν) = (ofSuper a).twist ν := by
  obtain ⟨A, rfl⟩ := RankThree.Auto.cls_surjective a
  rfl

@[simp] theorem ofSuper_scalar (a : RankThree.AutoClass F) (ω : ContinuousQuasiChar F) :
    (ofSuper a).Scalar ω ↔ a.Scalar ω := by
  obtain ⟨A, rfl⟩ := RankThree.Auto.cls_surjective a
  exact Iff.rfl

@[simp] theorem ofSuper_cuspidal (a : RankThree.AutoClass F) :
    (ofSuper a).Cuspidal := by
  obtain ⟨A, rfl⟩ := RankThree.Auto.cls_surjective a
  exact A.superc.cuspidal

theorem mem_range_ofSuper_iff (a : IrrClass F) : a ∈ Set.range ofSuper ↔ a.Cuspidal := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ofSuper_cuspidal b
  · obtain ⟨A, rfl⟩ := Irr.cls_surjective a
    intro h
    let B : RankThree.Auto F := ⟨A.space, A.rep, ⟨A.smooth, h, A.irr⟩⟩
    exact ⟨B.cls, rfl⟩

theorem range_ofSuper : Set.range (ofSuper (F := F)) = {a | a.Cuspidal} :=
  Set.ext mem_range_ofSuper_iff

end

end GL3LLC.Full
