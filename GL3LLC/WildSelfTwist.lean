import GL3LLC.SelfTwist
import GL3LLC.CyclicRestriction
import Mathlib.GroupTheory.PGroup

/-!
# Self-twists of irreducible representations of finite 3-groups

The image modulo its center is a nontrivial finite 3-group. A lift of a
nonidentity element in its center commutes up to scalar with the image
by Schur's lemma. The scalars form a nontrivial character.
-/

namespace GL3LLC.SelfTwist

open CategoryTheory MonomialInduction

variable {P : Type} [Group P] (V : FDRep ℂ P)

/-- A projectively central operator in the image intertwines a self-twist. -/
theorem of_projective_center [Nontrivial V] (t : P)
    (ht : ∀ g : P, ∃ c : ℂ, V.ρ t * V.ρ g = c • (V.ρ g * V.ρ t)) :
    ∃ χ : X V, ∀ g : P, V.ρ t * V.ρ g = (χ.val g : ℂ) • (V.ρ g * V.ρ t) := by
  choose a ha using ht
  have hu (g : P) : IsUnit (V.ρ g) := (V.ρ.toHomUnits g).isUnit
  let χ : P →* ℂ :=
    { toFun := a
      map_one' := by
        apply smul_left_injective ℂ (hu t).ne_zero
        simpa only [map_one, mul_one, one_mul, one_smul] using (ha 1).symm
      map_mul' := by
        intro g k
        apply smul_left_injective ℂ ((hu (g*k)).mul (hu t)).ne_zero
        change a (g*k) • (V.ρ (g*k) * V.ρ t) = (a g * a k) • (V.ρ (g*k) * V.ρ t)
        rw [← ha, map_mul, ← mul_assoc, ha g, smul_mul_assoc, mul_assoc,
          ha k, mul_smul_comm, smul_smul, mul_assoc] }
  refine ⟨⟨χ.toHomUnits, ?_⟩, ha⟩
  let L := LinearEquiv.ofBijective (V.ρ t) ((Module.End.isUnit_iff _).mp (hu t))
  refine ⟨Action.mkIso L.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change V.ρ t * V.ρ g = (a g • V.ρ g) * V.ρ t
  rw [ha, smul_mul_assoc]

/-- Lift a nonidentity central element of the quotient by the center. -/
private theorem exists_central_mod_center {H : Type} [Group H] [Finite H]
    (hp : IsPGroup 3 H) (hne : Subgroup.center H ≠ ⊤) :
    ∃ t : H, t ∉ Subgroup.center H ∧ ∀ g : H, t*g*(g*t)⁻¹ ∈ Subgroup.center H := by
  let q := QuotientGroup.mk' (Subgroup.center H)
  letI : Nontrivial (H ⧸ Subgroup.center H) := QuotientGroup.nontrivial_iff.mpr hne
  letI : Nontrivial (Subgroup.center (H ⧸ Subgroup.center H)) :=
    (hp.of_surjective q (QuotientGroup.mk'_surjective _)).center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : Subgroup.center (H ⧸ Subgroup.center H))
  obtain ⟨t,ht⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) z.val
  refine ⟨t, fun hc => hz (Subtype.ext (ht.symm.trans ((QuotientGroup.eq_one_iff t).mpr hc))),
    fun g => ?_⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change q (t*g*(g*t)⁻¹) = 1
  change q t = z.val at ht
  rw [map_mul, map_inv, map_mul, map_mul, ht, Subgroup.mem_center_iff.mp z.property (q g),
    mul_inv_cancel]

/-- In dimension greater than one, an irreducible image cannot be scalar. -/
private theorem nonscalar_image [Nontrivial V] (hd : 1 < Module.finrank ℂ V)
    (hi : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hs : ∀ g : P, ∃ a : ℂ, V.ρ g = a • (1 : Module.End ℂ V)) : False := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hstable (g : P) (w : V) (hw : w ∈ ℂ ∙ v) : V.ρ g w ∈ ℂ ∙ v := by
    obtain ⟨a,ha⟩ := hs g
    rw [ha, LinearMap.smul_apply, Module.End.one_apply]
    exact Submodule.smul_mem _ _ hw
  have hall := (hi _ hstable).resolve_left (mt Submodule.span_singleton_eq_bot.mp hv)
  have hdim : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton hv
  rw [hall, finrank_top] at hdim
  exact hd.ne hdim.symm

/-- A rank-three irreducible representation with finite 3-group image
has a nontrivial self-twist, including when the source group is infinite. -/
theorem exists_of_pgroup (hd : Module.finrank ℂ V = 3)
    (hi : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hf : Set.Finite (Set.range V.ρ))
    (hp : ∀ g : P, ∃ k : ℕ, V.ρ g ^ (3^k : ℕ) = 1) :
    ∃ χ : X V, χ ≠ 1 := by
  letI := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ V by omega)
  let H := V.ρ.toHomUnits.range
  let q : P →* H := V.ρ.toHomUnits.rangeRestrict
  have hq : Function.Surjective q := V.ρ.toHomUnits.rangeRestrict_surjective
  letI : Finite H := by
    letI := hf.to_subtype
    have hm (x : H) : x.val.val ∈ Set.range V.ρ := by
      obtain ⟨g,rfl⟩ := hq x
      exact ⟨g,rfl⟩
    exact Finite.of_injective (fun x : H => (⟨x.val.val,hm x⟩ : Set.range V.ρ))
      (fun x y he => Subtype.ext (Units.ext (congrArg Subtype.val he)))
  have hp' : IsPGroup 3 H := by
    intro x
    obtain ⟨g,rfl⟩ := hq x
    obtain ⟨k,hk⟩ := hp g
    refine ⟨k,Subtype.ext (Units.ext ?_)⟩
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    exact hk
  have hcenter (t : P) :
      q t ∈ Subgroup.center H ↔ ∀ g : P, V.ρ t * V.ρ g = V.ρ g * V.ρ t := by
    rw [Subgroup.mem_center_iff]
    constructor
    · intro ht g
      exact congrArg (fun x : H => x.val.val) (ht (q g)).symm
    · intro ht x
      obtain ⟨g,rfl⟩ := hq x
      exact Subtype.ext (Units.ext (ht g).symm)
  have hne : Subgroup.center H ≠ ⊤ := by
    intro htop
    refine nonscalar_image V (by omega) hi fun g =>
      CyclicRestriction.scalar_of_commuting V hi _ ((hcenter g).mp ?_)
    rw [htop]
    exact Subgroup.mem_top _
  obtain ⟨x,hx,hcentral⟩ := exists_central_mod_center hp' hne
  obtain ⟨t,rfl⟩ := hq x
  have ht (g : P) : ∃ c : ℂ, V.ρ t * V.ρ g = c • (V.ρ g * V.ρ t) := by
    have hz : q (t*g*(g*t)⁻¹) ∈ Subgroup.center H := by
      rw [map_mul, map_inv, map_mul, map_mul]
      exact hcentral (q g)
    obtain ⟨c,hc⟩ := CyclicRestriction.scalar_of_commuting V hi _ ((hcenter _).mp hz)
    refine ⟨c,?_⟩
    rw [← map_mul, ← map_mul, ← one_mul (V.ρ (g*t)), ← smul_mul_assoc, ← hc,
      ← map_mul, inv_mul_cancel_right]
  obtain ⟨χ,hχ⟩ := of_projective_center V t ht
  refine ⟨χ, fun h => hx ((hcenter t).mpr fun g => ?_)⟩
  rw [hχ, h, Subgroup.coe_one, MonoidHom.one_apply, Units.val_one, one_smul]

end GL3LLC.SelfTwist
