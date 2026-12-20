import GL3LLC.LocalPairEquiv

/-!
# The two unramified orbit parametrizations in every residue characteristic

Restriction of the local classification to this orbit space follows by
transporting the stabilizer under norm twists. This argument needs neither
the factor comparison nor an assumption on the residue characteristic.
-/
open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.LocalPair

open LocalWeil Section17ActualSelfTwists

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem twist_iff (r : TameWeil F) (ν : ContinuousQuasiChar F) :
    (BH.naive F r).val = (BH.naive F r).val.twist ν ↔ r.val = r.val.twist ν := by
  obtain ⟨P,rfl⟩ := (BH.induction_parametrization F).1 r
  rw [← naive_twist P ν (adm_twist P ν), ← parameter_twist P ν (adm_twist P ν)]
  exact ⟨fun h => congrArg Subtype.val ((BH.naive F).injective (Subtype.ext h)),
    fun h => congrArg (fun x => (BH.naive F x).val) (Subtype.ext h)⟩

theorem selfTwist_congr (A : Auto F) (R : Weil F)
    (h : ∀ ν : ContinuousQuasiChar F, A.cls = A.cls.twist ν ↔ R.cls = R.cls.twist ν)
    (ν : ContinuousQuasiChar F) :
    ν ∈ unramifiedSelfTwistingCharacters A.rep ↔ lift F ν ∈ unramifiedTwists F R.rep := by
  have he := h ν
  rw [← Auto.cls_twist, Auto.cls_eq_iff, ← Weil.cls_twist, Weil.cls_eq_iff] at he
  have hi : IsSelfTwist A.rep ν ↔ lift F ν ∈ SelfTwist.X R.rep :=
    (AutomorphicSelfTwist.inverse_equiv F A.rep ν).symm.trans he
  rw [mem_unramifiedTwists]
  change QuasiCharTrivialOnUnitFiltration F ν 0 ∧ IsSelfTwist A.rep ν ↔ _
  rw [hi, and_comm]
  apply and_congr_right
  intro _
  constructor
  · intro hu g hg
    apply hu
    rw [unitFiltration_zero]
    exact recMap_mem_unitGroup_of_mem_inertia F g hg
  · intro hu u hug
    obtain ⟨g,rfl⟩ := (reciprocity F).1 u
    rw [unitFiltration_zero] at hug
    exact hu g ((mem_inertia_iff_recMap_mem_unitGroup F g).mpr hug)

theorem number_congr (a : AutoClass F) (r : WeilClass F)
    (h : ∀ ν : ContinuousQuasiChar F, a = a.twist ν ↔ r = r.twist ν) :
    a.number = r.number := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  rw [Auto.number_cls, Weil.number_cls]
  let f : unramifiedSelfTwistingCharacters A.rep → unramifiedTwists F R.rep :=
    fun x => ⟨lift F x.val, (selfTwist_congr A R h x.val).mp x.property⟩
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨fun x y hxy => Subtype.ext (lift_injective F
    (congrArg Subtype.val hxy)), ?_⟩
  rintro ⟨μ,hμ⟩
  obtain ⟨ν,rfl⟩ := ((reciprocity F).2 μ).mp
    (smoothChar_selfTwist F R.rep R.sm (by rw [R.dim]; decide) μ hμ.1)
  exact ⟨⟨ν, (selfTwist_congr A R h ν).mpr hμ⟩, rfl⟩

theorem naive_number (r : TameWeil F) : (BH.naive F r).val.number = r.val.number :=
  number_congr _ _ (twist_iff r)

variable (F)

noncomputable def unramifiedEquiv :
    {r : WeilClass F // r.number = 3} ≃ {a : AutoClass F // a.number = 3} where
  toFun r := ⟨_, (naive_number ⟨r.val, r.property.symm ▸ essentiallyTame_three F⟩).trans r.property⟩
  invFun a := by
    let b : TameAuto F := ⟨a.val, a.property.symm ▸ essentiallyTame_three F⟩
    exact ⟨((BH.naive F).symm b).val, by
      rw [← naive_number, Equiv.apply_symm_apply]
      exact a.property⟩
  left_inv r := Subtype.ext (congrArg (fun s : TameWeil F => s.val) ((BH.naive F).symm_apply_apply ⟨r.val, r.property.symm ▸ essentiallyTame_three F⟩))
  right_inv a := Subtype.ext (congrArg (fun s : TameAuto F => s.val) ((BH.naive F).apply_symm_apply ⟨a.val, a.property.symm ▸ essentiallyTame_three F⟩))

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
  [Module.Finite F L] [IsGalois F L] (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)

noncomputable def orbitEquiv : Orbit F L ≃ {a : AutoClass F // a.number = 3} :=
  (weilEquiv F L hdeg hres).trans (unramifiedEquiv F)

theorem orbitEquiv_apply (ξ : Reg F L) :
    (orbitEquiv F L hdeg hres (orbit F L ξ)).val =
      (BH.naive F (unramifiedPair F L hdeg hres ξ).parameter).val := rfl

end GL3LLC.RankThree.LocalPair
