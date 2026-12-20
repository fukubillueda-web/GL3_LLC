import GL3LLC.CubicInertiaDegree
import GL3LLC.LocalWeilUnramified
import GL3LLC.WeilProjectiveRigidity

/-!
# Unramified self-twists in rank three

Evaluation at a Frobenius lift embeds the unramified self-twists in the
cube roots of unity. In residue degree three every unramified cubic
character kills the inducing Weil group, by the valuation of the norm.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory MonomialInduction

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (V : FDRep ℂ (W F))

/-- The self-twisting characters which are trivial on inertia. -/
def unramifiedTwists : Subgroup (W F →* ℂˣ) where
  carrier := {μ | μ ∈ SelfTwist.X V ∧ unramified F μ}
  one_mem' := ⟨(SelfTwist.X V).one_mem, fun _ _ => rfl⟩
  mul_mem' := fun h k => ⟨(SelfTwist.X V).mul_mem h.1 k.1, fun g hg => by
    rw [MonoidHom.mul_apply, h.2 g hg, k.2 g hg, one_mul]⟩
  inv_mem' := fun h => ⟨(SelfTwist.X V).inv_mem h.1, fun g hg => by
    rw [MonoidHom.inv_apply, h.2 g hg, inv_one]⟩

theorem mem_unramifiedTwists (μ : W F →* ℂˣ) :
    μ ∈ unramifiedTwists F V ↔ μ ∈ SelfTwist.X V ∧ unramified F μ := Iff.rfl

theorem unramifiedTwists_dvd_three (hd : Module.finrank ℂ V = 3) :
    Nat.card (unramifiedTwists F V) ∣ 3 := by
  obtain ⟨t, ht⟩ := (frobenius_degree F).1
  let e : unramifiedTwists F V →* ℂˣ :=
    { toFun := fun μ => μ.val t
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hi : Function.Injective e := by
    intro μ ν h
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    obtain ⟨k, a, ha, rfl⟩ := exists_zpow_mul_inertia F t ht g
    change μ.val t = ν.val t at h
    rw [map_mul, map_mul, map_zpow, map_zpow, h, μ.property.2 a ha, ν.property.2 a ha]
  have hle : e.range ≤ rootsOfUnity 3 ℂ := by
    rintro _ ⟨μ, rfl⟩
    have hc := SelfTwist.pow_finrank V μ.val μ.property.1
    rw [hd] at hc
    change μ.val t ∈ rootsOfUnity 3 ℂ
    rw [mem_rootsOfUnity, ← MonoidHom.pow_apply, hc, MonoidHom.one_apply]
  have hdv := Subgroup.card_dvd_of_le hle
  rwa [(Complex.isPrimitiveRoot_exp 3 (by decide)).card_rootsOfUnity,
    ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv] at hdv

/-- A rank-three representation has either one or three unramified self-twists. -/
theorem unramifiedTwists_three (hd : Module.finrank ℂ V = 3) :
    Nat.card (unramifiedTwists F V) = 3 ↔
      ∃ μ : SelfTwist.X V, μ ≠ 1 ∧ unramified F μ.val := by
  constructor
  · intro h
    letI : Finite (unramifiedTwists F V) := (Nat.card_pos_iff.mp (by omega :
      0 < Nat.card (unramifiedTwists F V))).2
    haveI : Nontrivial (unramifiedTwists F V) :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨μ, hμ⟩ := exists_ne (1 : unramifiedTwists F V)
    refine ⟨⟨μ.val, μ.property.1⟩, fun he => hμ ?_, μ.property.2⟩
    exact Subtype.ext (congrArg (fun m : SelfTwist.X V => m.val) he)
  · rintro ⟨μ, hμ, hu⟩
    apply ((Nat.dvd_prime Nat.prime_three).mp (unramifiedTwists_dvd_three F V hd)).resolve_left
    intro h
    have he : μ.val ∈ unramifiedTwists F V := ⟨μ.property, hu⟩
    rw [Subgroup.card_eq_one.mp h, Subgroup.mem_bot] at he
    exact hμ (Subtype.ext he)

theorem exists_unramified_cube :
    ∃ μ : W F →* ℂˣ, μ ≠ 1 ∧ unramified F μ ∧ μ^3 = 1 := by
  let z := Units.mk0 (Complex.exp (2 * ↑Real.pi * Complex.I / ↑(3 : ℕ))) (Complex.exp_ne_zero _)
  have hz := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨μ, hu, he⟩ := exists_unramified F z
  obtain ⟨t, ht⟩ := (frobenius_degree F).1
  refine ⟨μ, ?_, hu, ?_⟩
  · intro h
    have he' : z = 1 := (he t ht).symm.trans (DFunLike.congr_fun h t)
    exact hz.ne_one (by decide) (congrArg Units.val he')
  · apply unramified_eq_one F _ _ t ht
    · rw [MonoidHom.pow_apply, he t ht]
      exact Units.ext hz.pow_eq_one
    · intro g hg
      rw [MonoidHom.pow_apply, hu g hg, one_pow]

section Induction

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
  [Module.Finite F L] [Algebra.IsSeparable F L]

/-- An unramified cubic character restricts trivially in residue degree three. -/
theorem unramified_cube_inclusion (hres : residueDegree F L = 3)
    (μ : W F →* ℂˣ) (hu : unramified F μ) (hc : μ^3 = 1) :
    μ.comp (inclusion F L) = 1 := by
  apply MonoidHom.ext
  intro g
  let n := unitOrder L (recMap L g)
  obtain ⟨x, hx⟩ := exists_ord_eq F n
  have hne : x ≠ 0 := (ord_ne_top_iff F).mp (by rw [hx]; exact WithTop.coe_ne_top)
  obtain ⟨a, ha⟩ := (reciprocity F).1 (Units.mk0 x hne)
  have hi : inclusion F L g / a ^ 3 ∈ inertia F := by
    rw [mem_inertia_iff_recMap_mem_unitGroup, mem_unitGroup_iff_ord_eq_zero, map_div,
      recMap_inclusion, map_pow, ha, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_mk0, ord_div, ord_pow, coe_normUnits, ord_norm, hres, hx, ord_coe_eq_unitOrder]
    change (3 : ℕ) • ((n : ℤ) : WithTop ℤ) - (3 : ℕ) • ((n : ℤ) : WithTop ℤ) = 0
    rw [← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero]
  have h := hu _ hi
  rw [map_div, map_pow, ← MonoidHom.pow_apply, hc, MonoidHom.one_apply, div_one] at h
  exact h

theorem unramifiedTwists_induced (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)
    (ξ : ContinuousQuasiChar L) : Nat.card (unramifiedTwists F (induced F L ξ)) = 3 := by
  apply (unramifiedTwists_three F _ ((induced_finrank F L ξ).trans hdeg)).mpr
  obtain ⟨μ, hμ, hu, hc⟩ := exists_unramified_cube F
  have ht := (frame F L).twist_rep_iso (lift L ξ) μ
  have hi : μ.comp (frame F L).i = 1 := unramified_cube_inclusion F L hres μ hu hc
  rw [hi, show lift L ξ * 1 = lift L ξ by ext; simp] at ht
  exact ⟨⟨μ, Nonempty.map Iso.symm ht⟩, fun h => hμ (congrArg Subtype.val h), hu⟩

end Induction

theorem unramifiedTwists_iso (V' : FDRep ℂ (W F)) (i : V ≅ V') :
    unramifiedTwists F V = unramifiedTwists F V' := by
  apply Subgroup.ext
  intro μ
  rw [mem_unramifiedTwists, mem_unramifiedTwists]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨e⟩
    exact ⟨i.symm ≪≫ e ≪≫ twistCongr i μ⟩
  · rintro ⟨e⟩
    exact ⟨i ≪≫ e ≪≫ twistCongr i.symm μ⟩

private theorem unramifiedTwists_le_twist (ν : W F →* ℂˣ) :
    unramifiedTwists F V ≤ unramifiedTwists F (twist V ν) := by
  rintro μ ⟨⟨e⟩, hu⟩
  have he : twist (twist V μ) ν = twist (twist V ν) μ := by
    rw [twist_twist, twist_twist, show μ * ν = ν * μ by ext; simp [mul_comm]]
  exact ⟨⟨twistCongr e ν ≪≫ eqToIso he⟩, hu⟩

theorem unramifiedTwists_twist (ν : W F →* ℂˣ) :
    unramifiedTwists F (twist V ν) = unramifiedTwists F V := by
  refine le_antisymm ?_ (unramifiedTwists_le_twist F V ν)
  have h := unramifiedTwists_le_twist F (twist V ν) ν⁻¹
  rwa [twist_twist, show ν * ν⁻¹ = 1 by ext; simp, twist_one] at h

end GL3LLC.LocalWeil
