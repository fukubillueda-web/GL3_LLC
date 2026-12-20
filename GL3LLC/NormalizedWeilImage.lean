import GL3LLC.RankThreePrime
import GL3LLC.LocalWeilFrobenius

/-!
# Finite Weil images at normalized determinant

A normalized determinant takes all its values on inertia. Smoothness
makes that image finite. An irreducible representation with finite-order
determinant then factors through a finite Galois group.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open CategoryTheory LocalWeil CubicInductionConstant FiniteGaloisRepresentations

namespace LocalWeil

/-- A smooth finite-image representation is inflated from the finite Galois
group cut out by its kernel. -/
theorem exists_galois_inflation (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (V : FDRep ℂ (W F)) (hs : smooth F V)
    (hf : Set.Finite (Set.range V.ρ)) :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T) (U : FDRep ℂ (T ≃ₐ[F] T)),
      Nonempty (resRep (projection F T (galoisEmbedding F T)) U ≅ V) := by
  let f := V.ρ.toHomUnits
  have hfin : Finite f.range := by
    let j : f.range → Set.range V.ρ :=
      fun x => ⟨x.val.val, by obtain ⟨g,hg⟩ := x.property; exact ⟨g,congrArg Units.val hg⟩⟩
    letI : Finite (Set.range V.ρ) := hf
    exact Finite.of_injective j fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h))
  have hn : f.ker.index ≠ 0 := by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'
  obtain ⟨S,hS⟩ := hs
  obtain ⟨T,i,v,t,l,a,u,d,gal,hker,_⟩ := exists_inclusion F f.ker hn
    ⟨S, fun g hg => MonoidHom.mem_ker.mpr (Units.ext (hS g hg))⟩
  have hle : (inclusion F T).range ≤ V.ρ.ker := by
    rw [hker]
    exact fun g hg => MonoidHom.mem_ker.mpr (congrArg Units.val (MonoidHom.mem_ker.mp hg))
  let q := QuotientGroup.lift _ V.ρ hle
  let ρ : Representation ℂ (T ≃ₐ[F] T) V := q.comp (inclusionQuotientEquiv F T).symm.toMonoidHom
  have he : ρ.comp (projection F T (galoisEmbedding F T)) = V.ρ := by
    apply MonoidHom.ext
    intro g
    change q ((inclusionQuotientEquiv F T).symm (projection F T (galoisEmbedding F T) g)) = _
    rw [← inclusionQuotientEquiv_mk, MulEquiv.symm_apply_apply]
    rfl
  refine ⟨T,i,v,t,l,a,u,d,gal,FDRep.of ρ,?_⟩
  change Nonempty (FDRep.of (V := V) (ρ.comp _) ≅ FDRep.of (V := V) V.ρ)
  rw [he]
  exact ⟨Iso.refl _⟩

end LocalWeil

namespace RankThree

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- After dividing by a power of the uniformizer, the determinant has the
same value on an inertia element. -/
theorem Weil.finite_of_normalized (R : Weil F) (π : Fˣ) (hπ : ord F (π : F) = 1)
    (h : R.det π = 1) : Set.Finite (Set.range R.rep.ρ) := by
  obtain ⟨a,ha⟩ := (reciprocity F).1 π
  have hpow (n : ℤ) : ord F ((π : F) ^ n) = (n : WithTop ℤ) := by
    rw [ord_zpow, hπ]
    cases n with
    | ofNat n => simp
    | negSucc n => rw [negSucc_zsmul]; simp [Int.negSucc_eq]
  let χ := determinantCharacter R.rep
  let J := LinearMap.det '' (R.rep.ρ '' (inertia F : Set (W F)))
  have hfin : Finite J := (finite_inertia_image F R.rep R.sm).image LinearMap.det
  have hmem (g : W F) : (χ g : ℂ) ∈ J := by
    let n := unitOrder F (recMap F g)
    have hI : g / a ^ n ∈ inertia F := by
      rw [mem_inertia_iff_recMap_mem_unitGroup, mem_unitGroup_iff_ord_eq_zero,
        map_div, map_zpow, ha, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
        ord_div, hpow, ord_coe_eq_unitOrder]
      rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero]
    have hχ : χ a = 1 := by rw [show χ = lift F R.det from R.det_spec, lift_apply, ha, h]
    refine ⟨R.rep.ρ (g / a ^ n), ⟨_,hI,rfl⟩, ?_⟩
    change (χ (g / a ^ n) : ℂ) = _
    rw [map_div, map_zpow, hχ, one_zpow, div_one]
  let j : χ.range → J :=
    fun x => ⟨x.val.val, by obtain ⟨g,hg⟩ := x.property; rw [← hg]; exact hmem g⟩
  haveI : Finite χ.range :=
    Finite.of_injective j fun _ _ he => Subtype.ext (Units.ext (congrArg Subtype.val he))
  apply finite_image_of_finite_determinant F R.rep R.sm R.irr
  refine ⟨Nat.card χ.range,Nat.card_pos,MonoidHom.ext fun g => ?_⟩
  rw [MonoidHom.pow_apply, MonoidHom.one_apply]
  exact congrArg Subtype.val (pow_card_eq_one' (x := χ.rangeRestrict g))

/-- Finite image for every representative of the isomorphism class. -/
def WeilClass.FiniteImage (r : WeilClass F) : Prop :=
  ∀ R : Weil F, R.cls = r → Set.Finite (Set.range R.rep.ρ)

theorem WeilClass.finite_of_normalized (r : WeilClass F) (π : Fˣ)
    (hπ : ord F (π : F) = 1) (h : r.det π = 1) : r.FiniteImage := by
  rintro R rfl
  exact R.finite_of_normalized π hπ h

theorem NormalizedWeil.finite_image {π : Fˣ} {m : ℕ} (r : NormalizedWeil π m)
    (hπ : ord F (π : F) = 1) : r.val.FiniteImage :=
  r.val.finite_of_normalized π hπ r.property.2

end RankThree
end GL3LLC
