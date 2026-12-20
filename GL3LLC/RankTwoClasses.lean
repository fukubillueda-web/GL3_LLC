import GL3LLC.RankThreeMatching
import GL3LLC.StandardWeilL
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Isomorphism classes of rank-two supercuspidal and Weil representations

For GL₂, smoothness means that every vector has open stabilizer. The
Jacquet module for the upper unipotent group vanishes when its coinvariant
relations span the whole space. Both these properties are preserved by
determinant twists. On the Weil side the determinant, epsilon factor and
standard L-factor descend to isomorphism classes.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankTwo

open CategoryTheory LocalWeil CubicInductionConstant

noncomputable section

abbrev Mat (F : Type) := Matrix (Fin 2) (Fin 2) F

abbrev Group2 (F : Type) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F

section Groups

variable {F : Type} [Field F] {V V' : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] (ρ : Representation ℂ (Group2 F) V)

/-- The subgroup fixing a vector in the representation. -/
def stabilizer (v : V) : Subgroup (Group2 F) where
  carrier := {g | ρ g v = v}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change ρ g v = v at hg
    change ρ h v = v at hh
    change ρ (g * h) v = v
    rw [map_mul, Module.End.mul_apply, hh, hg]
  inv_mem' := by
    intro g hg
    change ρ g v = v at hg
    change ρ g⁻¹ v = v
    exact calc
      ρ g⁻¹ v = ρ g⁻¹ (ρ g v) := congrArg (ρ g⁻¹) hg.symm
      _ = v := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

/-- The standard upper unipotent radical of GL₂. -/
def IsUpperUnipotent (g : Group2 F) : Prop :=
  g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ g.val 1 0 = 0

theorem IsUpperUnipotent.det {g : Group2 F} (h : IsUpperUnipotent g) :
    Matrix.GeneralLinearGroup.det g = 1 := by
  apply Units.ext
  change Matrix.det g.val = 1
  simp [Matrix.det_fin_two, h.1, h.2.1, h.2.2]

/-- Vanishing of the upper unipotent Jacquet module. -/
def IsCuspidal : Prop :=
  Submodule.span ℂ {w | ∃ g : Group2 F, IsUpperUnipotent g ∧
    ∃ v : V, w = ρ g v - v} = ⊤

variable [TopologicalSpace F]

/-- Smooth irreducible cuspidal representations of GL₂. -/
structure IsSupercuspidal : Prop where
  smooth : ∀ v : V, IsOpen (stabilizer ρ v : Set (Group2 F))
  cuspidal : IsCuspidal ρ
  irreducible : Representation.IsIrreducible ρ

/-- The twist by the character `ν ∘ det`. -/
def twistRep (ν : ContinuousQuasiChar F) : Representation ℂ (Group2 F) V where
  toFun g := (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp [map_mul, Module.End.mul_apply, smul_smul, mul_comm]

@[simp] theorem twistRep_apply (ν : ContinuousQuasiChar F) (g : Group2 F) (v : V) :
    twistRep ρ ν g v = (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • ρ g v := rfl

@[simp] theorem twistRep_one : twistRep ρ 1 = ρ := by
  ext g v
  simp

theorem twistRep_mul (ν η : ContinuousQuasiChar F) :
    twistRep (twistRep ρ ν) η = twistRep ρ (ν * η) := by
  ext g v
  simp [smul_smul, mul_comm]

def twistRepEquiv {ρ : Representation ℂ (Group2 F) V}
    {σ : Representation ℂ (Group2 F) V'} (ν : ContinuousQuasiChar F)
    (e : Representation.Equiv ρ σ) : Representation.Equiv (twistRep ρ ν) (twistRep σ ν) where
  __ := e.toLinearEquiv
  isIntertwining' g := by
    ext v
    change e.toLinearEquiv (twistRep ρ ν g v) = twistRep σ ν g (e.toLinearEquiv v)
    rw [twistRep_apply, twistRep_apply, map_smul]
    exact congrArg (fun w => (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • w)
      (Representation.IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v)

private def twistOrderIso (ν : ContinuousQuasiChar F) :
    Subrepresentation ρ ≃o Subrepresentation (twistRep ρ ν) where
  toFun U :=
    { toSubmodule := U.toSubmodule
      apply_mem_toSubmodule := fun g _ hv =>
        U.toSubmodule.smul_mem (ν (Matrix.GeneralLinearGroup.det g) : ℂ)
          (U.apply_mem_toSubmodule g hv) }
  invFun U :=
    { toSubmodule := U.toSubmodule
      apply_mem_toSubmodule := by
        intro g v hv
        have h := U.toSubmodule.smul_mem
          (ν (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ (U.apply_mem_toSubmodule g hv)
        simpa only [twistRep_apply, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul] using h }
  left_inv _ := by apply Subrepresentation.toSubmodule_injective; rfl
  right_inv _ := by apply Subrepresentation.toSubmodule_injective; rfl
  map_rel_iff' := by rfl

theorem IsSupercuspidal.twist [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {ρ : Representation ℂ (Group2 F) V} (hρ : IsSupercuspidal ρ)
    (ν : ContinuousQuasiChar F) : IsSupercuspidal (twistRep ρ ν) where
  smooth v := by
    let χ := canonicalLocalQuasiCharData F ν
    let H : Subgroup (Group2 F) :=
      (unitFiltration F χ.conductor).comap Matrix.GeneralLinearGroup.det
    have ho : IsOpen (H : Set (Group2 F)) :=
      (unitFiltration_isOpen F _).preimage Matrix.GeneralLinearGroup.continuous_det
    apply Subgroup.isOpen_mono (H₁ := stabilizer ρ v ⊓ H) _ ((hρ.smooth v).inter ho)
    intro g hg
    have hv : ρ g v = v := hg.1
    have hν : ν (Matrix.GeneralLinearGroup.det g) = 1 := χ.isConductor.trivial _ hg.2
    change twistRep ρ ν g v = v
    rw [twistRep_apply, hν, Units.val_one, hv, one_smul]
  cuspidal := by
    have he : IsCuspidal (twistRep ρ ν) = IsCuspidal ρ := by
      unfold IsCuspidal
      congr 2
      ext w
      constructor <;> rintro ⟨g, hg, v, hv⟩ <;> exact ⟨g, hg, v, by simpa [hg.det] using hv⟩
    exact he.symm ▸ hρ.cuspidal
  irreducible := (OrderIso.isSimpleOrder_iff (twistOrderIso ρ ν)).mp hρ.irreducible

end Groups

/-- A supercuspidal complex representation of GL₂(F). -/
structure Auto (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  space : Type
  [add : AddCommGroup space]
  [modul : Module ℂ space]
  rep : Representation ℂ (Group2 F) space
  superc : IsSupercuspidal rep

attribute [instance] Auto.add Auto.modul

/-- An irreducible smooth Weil representation of dimension two. -/
structure Weil (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  rep : FDRep ℂ (W F)
  dim : Module.finrank ℂ rep = 2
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

/-- The set of irreducible two-dimensional Weil isomorphism classes. -/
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

/-- The determinant twist on the same underlying complex vector space. -/
def Auto.twist (A : Auto F) (ν : ContinuousQuasiChar F) : Auto F where
  space := A.space
  rep := twistRep A.rep ν
  superc := A.superc.twist ν

/-- Twisting by the character obtained from local reciprocity. -/
def Weil.twist (A : Weil F) (ν : ContinuousQuasiChar F) : Weil F where
  rep := MonomialInduction.twist A.rep (lift F ν)
  dim := A.dim
  sm := smooth_twist F A.rep ν A.sm
  irr := CubicWeil.irreducible_twist F A.rep (lift F ν) A.irr

theorem Auto.twist_apply (A : Auto F) (ν : ContinuousQuasiChar F) (g : Group2 F) (v : A.space) :
    (A.twist ν).rep g v = (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • A.rep g v := rfl

theorem Weil.twist_apply (R : Weil F) (ν : ContinuousQuasiChar F) (g : W F) (v : R.rep) :
    (R.twist ν).rep.ρ g v = (ν (recMap F g) : ℂ) • R.rep.ρ g v := rfl

def AutoClass.twist (a : AutoClass F) (ν : ContinuousQuasiChar F) : AutoClass F :=
  Quotient.map (fun A : Auto F => A.twist ν)
    (by rintro _ _ ⟨e⟩; exact ⟨twistRepEquiv ν e⟩) a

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
    (twistRep (twistRep A.rep ν) η)
    (twistRep A.rep (ν * η)))
  rw [twistRep_mul]
  exact ⟨Representation.Equiv.refl _⟩

@[simp] theorem twist_one (a : AutoClass F) : a.twist 1 = a := by
  obtain ⟨A, rfl⟩ := Auto.cls_surjective a
  rw [← Auto.cls_twist, Auto.cls_eq_iff]
  change Nonempty (Representation.Equiv (twistRep A.rep 1) A.rep)
  rw [twistRep_one]
  exact ⟨Representation.Equiv.refl _⟩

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

/-- Action of scalar matrices through the specified quasi-character. -/
def Auto.Scalar (A : Auto F) (ω : ContinuousQuasiChar F) : Prop :=
  ∀ (t : Fˣ) (v : A.space), A.rep (Units.map (algebraMap F (Mat F)).toMonoidHom t) v =
    (ω t : ℂ) • v

theorem Auto.scalar_iso {A B : Auto F} (e : Representation.Equiv A.rep B.rep)
    {ω : ContinuousQuasiChar F} (h : A.Scalar ω) : B.Scalar ω := by
  intro t v
  obtain ⟨w,rfl⟩ := e.toLinearEquiv.surjective v
  have he : e.toLinearEquiv (A.rep (Units.map (algebraMap F (Mat F)).toMonoidHom t) w) =
      B.rep (Units.map (algebraMap F (Mat F)).toMonoidHom t) (e.toLinearEquiv w) :=
    Representation.IntertwiningMap.isIntertwining A.rep B.rep e.toIntertwiningMap _ w
  rw [← he, h t, map_smul]

def AutoClass.Scalar (a : AutoClass F) (ω : ContinuousQuasiChar F) : Prop :=
  Quotient.lift (s := Auto.setoid (F := F)) (fun A : Auto F => A.Scalar ω)
    (fun A B ⟨e⟩ => propext ⟨Auto.scalar_iso (A := A) (B := B) e,
      Auto.scalar_iso (A := B) (B := A) e.symm⟩) a

theorem Auto.scalar_cls (A : Auto F) (ω : ContinuousQuasiChar F) :
    A.cls.Scalar ω ↔ A.Scalar ω := Iff.rfl

theorem AutoClass.scalar_twist {a : AutoClass F} {ω : ContinuousQuasiChar F}
    (h : a.Scalar ω) (ν : ContinuousQuasiChar F) :
    (a.twist ν).Scalar (ω * ν ^ 2) := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  change A.Scalar ω at h
  change (A.twist ν).Scalar _
  unfold Auto.twist Auto.Scalar
  dsimp only
  intro t v
  have hd : Matrix.GeneralLinearGroup.det
      (Units.map (algebraMap F (Mat F)).toMonoidHom t) = t ^ 2 := by
    apply Units.ext
    change Matrix.det (algebraMap F (Mat F) (t:F)) = ↑(t ^ 2)
    simp [Algebra.algebraMap_eq_smul_one]
  rw [twistRep_apply, hd, h t, map_pow, smul_smul, mul_comm]
  simp [pow_succ]

def Weil.det (R : Weil F) : ContinuousQuasiChar F :=
  (determinant_lift F R.rep R.sm).choose

theorem Weil.det_spec (R : Weil F) : determinantCharacter R.rep = lift F R.det :=
  (determinant_lift F R.rep R.sm).choose_spec

theorem Weil.det_iso (R S : Weil F) (i : R.rep ≅ S.rep) : R.det = S.det := by
  apply lift_injective F
  rw [← R.det_spec, ← S.det_spec]
  symm
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change LinearMap.det (S.rep.ρ g) = LinearMap.det (R.rep.ρ g)
  rw [FDRep.Iso.conj_ρ i]
  exact LinearMap.det_conj _ (FDRep.isoToLinearEquiv i)

def WeilClass.det : WeilClass F → ContinuousQuasiChar F :=
  Quotient.lift Weil.det (fun R S ⟨i⟩ => R.det_iso S i)

theorem Weil.det_cls (R : Weil F) : R.cls.det = R.det := rfl

theorem WeilClass.det_twist (r : WeilClass F) (ν : ContinuousQuasiChar F) :
    (r.twist ν).det = r.det * ν ^ 2 := by
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  rw [← Weil.cls_twist, Weil.det_cls, Weil.det_cls]
  apply lift_injective F
  rw [← Weil.det_spec, lift_mul, ← Weil.det_spec]
  change determinantCharacter (MonomialInduction.twist R.rep (lift F ν)) = _
  rw [MonomialInduction.determinantCharacter_twist, R.dim]
  congr 1
  ext g
  simp [pow_succ]

def WeilClass.eps (r : WeilClass F) (ψ : LocalAddCharData F) (s : ℂ) : ℂ :=
  Quotient.lift (s := Weil.setoid (F := F)) (fun R : Weil F => LocalWeil.epsilon F R.rep ψ s)
    (fun R S ⟨i⟩ => LocalWeil.epsilon_iso F _ _ R.sm S.sm i ψ s) r

theorem Weil.eps_cls (R : Weil F) (ψ : LocalAddCharData F) (s : ℂ) :
    R.cls.eps ψ s = LocalWeil.epsilon F R.rep ψ s := rfl

theorem Weil.standardL_eq_one (R : Weil F) (Φ : W F) (s : ℂ) :
    standardL F R.rep Φ s = 1 :=
  LocalWeil.standardL_eq_one F R.rep R.irr (by rw [R.dim]; decide) Φ s

theorem Weil.standardL_twist (R : Weil F) (ν : ContinuousQuasiChar F) (Φ : W F) (s : ℂ) :
    standardL F (R.twist ν).rep Φ s = 1 :=
  (R.twist ν).standardL_eq_one Φ s

/-- The standard factor descended to isomorphism classes. -/
def WeilClass.standardL (R : WeilClass F) (Φ : W F) (s : ℂ) : ℂ :=
  Quotient.lift (fun A : Weil F => LocalWeil.standardL F A.rep Φ s)
    (fun A B _ => (A.standardL_eq_one Φ s).trans (B.standardL_eq_one Φ s).symm) R

@[simp] theorem Weil.standardL_cls (R : Weil F) (Φ : W F) (s : ℂ) :
    R.cls.standardL Φ s = LocalWeil.standardL F R.rep Φ s := rfl

@[simp] theorem WeilClass.standardL_eq_one (R : WeilClass F) (Φ : W F) (s : ℂ) :
    R.standardL Φ s = 1 := by
  obtain ⟨A, rfl⟩ := Weil.cls_surjective R
  exact A.standardL_eq_one Φ s

theorem WeilClass.standardL_twist (R : WeilClass F) (ν : ContinuousQuasiChar F)
    (Φ : W F) (s : ℂ) : (R.twist ν).standardL Φ s = 1 :=
  (R.twist ν).standardL_eq_one Φ s

end
end GL3LLC.RankTwo
