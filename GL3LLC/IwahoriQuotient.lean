import GL3LLC.IwahoriIndex

/-!
# The central and congruence quotient of the normalizer

The order of the determinant modulo three detects exactly the three
possible shifts after dividing out the chosen scalar uniformizer.
Intersecting the denominator with the Iwahori unit group removes the
central powers, leaving just the positive congruence group.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

abbrev scalars (F : Type) [Field F] : Fˣ →* Group3 F :=
  Units.map (algebraMap F (Mat F)).toMonoidHom

theorem scalar_layer (x : Fˣ) :
    InIwahoriPower F (3 * unitOrder F x) (scalars F x).val := by
  intro i j
  change (algebraMap F (Mat F) (x : F)) i j ∈ _
  rw [Matrix.algebraMap_matrix_apply]
  split_ifs with h
  · subst j
    rw [mem_lattice,Algebra.algebraMap_self_apply,ord_coe_eq_unitOrder]
    apply WithTop.coe_le_coe.mpr
    unfold entryDepth
    omega
  · exact zero_mem _

theorem scalar_shift (x : Fˣ) : HasShift F (3 * unitOrder F x) (scalars F x) := by
  refine ⟨scalar_layer x,?_⟩
  rw [← map_inv,← mul_neg,← order_inv]
  exact scalar_layer _

def scalarK (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Fˣ →* K F :=
  (scalars F).codRestrict (K F) (fun x => ⟨_,scalar_shift x⟩)

theorem commute_scalar (g : K F) (x : Fˣ) : Commute g (scalarK F x) := by
  apply Subtype.ext
  apply Units.ext
  exact (Algebra.commutes (x:F) g.val.val).symm

instance central_normal (π : Fˣ) : (Subgroup.zpowers (scalarK F π)).Normal where
  conj_mem h hh g := by
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    rw [((commute_scalar g π).zpow_right k).eq,mul_inv_cancel_right]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _

variable (F)

def indexHom : K F →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (unitOrder F (Matrix.GeneralLinearGroup.det g.val))
  map_one' := by
    apply Multiplicative.toAdd.injective
    change unitOrder F (Matrix.GeneralLinearGroup.det (1 : Group3 F)) = 0
    exact (shift_one F).order
  map_mul' g h := by
    change Multiplicative.ofAdd (unitOrder F (Matrix.GeneralLinearGroup.det (g.val*h.val))) =
      Multiplicative.ofAdd (_ + _)
    rw [map_mul,order_mul]; rfl

theorem indexHom_shift (g : K F) : HasShift F (indexHom F g).toAdd g.val := by
  obtain ⟨r,hr⟩ := (mem_K F g).mp g.property
  change HasShift F (unitOrder F (Matrix.GeneralLinearGroup.det g.val)) g.val
  rwa [hr.order]

theorem indexHom_one_iff (g : K F) :
    indexHom F g = 1 ↔ g.val ∈ I F := by
  constructor
  · intro h
    have k := indexHom_shift F g
    rw [h] at k
    exact k
  · intro h
    exact Multiplicative.toAdd.injective ((mem_I F g).mp h).order

theorem indexHom_scalar (x : Fˣ) : (indexHom F (scalarK F x)).toAdd = 3 * unitOrder F x :=
  (scalar_shift x).order

def degreeMod : K F →* Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (((indexHom F g).toAdd : ℤ) : ZMod 3)
  map_one' := by simp
  map_mul' g h := by simp

variable {F}

theorem scalar_uniformizer (π : Fˣ) (hπ : ord F (π : F) = 1) :
    (indexHom F (scalarK F π)).toAdd = 3 := by
  rw [indexHom_scalar]
  have h : unitOrder F π = 1 := WithTop.coe_injective (by rwa [← ord_coe_eq_unitOrder])
  rw [h,mul_one]

theorem indexHom_zpow (π : Fˣ) (hπ : ord F (π:F) = 1) (z : ℤ) :
    (indexHom F (scalarK F π ^ z)).toAdd = z * 3 := by
  rw [map_zpow,toAdd_zpow,scalar_uniformizer π hπ,zsmul_eq_mul,Int.cast_id]

theorem degreeMod_kernel (π : Fˣ) (hπ : ord F (π : F) = 1) :
    (degreeMod F).ker = Subgroup.zpowers (scalarK F π) ⊔ (I F).subgroupOf (K F) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_sup_of_normal_left]
  change Multiplicative.ofAdd (((indexHom F g).toAdd : ℤ) : ZMod 3) = 1 ↔ _
  rw [← Multiplicative.toAdd.injective.eq_iff]
  change (((indexHom F g).toAdd : ℤ) : ZMod 3) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨scalarK F π ^ z,Subgroup.mem_zpowers_iff.mpr ⟨z,rfl⟩,
      (scalarK F π ^ z)⁻¹ * g,?_,mul_inv_cancel_left _ _⟩
    rw [Subgroup.mem_subgroupOf,← indexHom_one_iff]
    apply Multiplicative.toAdd.injective
    rw [map_mul,map_inv,toAdd_mul,toAdd_inv,indexHom_zpow π hπ,hz]
    simp
    ring
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rw [map_mul,(indexHom_one_iff F b).mpr hb,mul_one,indexHom_zpow π hπ]
    exact ⟨z,by norm_num; ring⟩

variable (π : Fˣ) (m : ℕ)

def denominator : Subgroup (K F) :=
  Subgroup.zpowers (scalarK F π) ⊔ (U F ((m:ℤ)+1) (by omega)).subgroupOf (K F)

instance denominator_normal : (denominator π m).Normal :=
  Subgroup.sup_normal _ _

abbrev Kbar := (K F) ⧸ denominator π m

def project : K F →* Kbar π m := QuotientGroup.mk' _

theorem denominator_I (hπ : ord F (π:F) = 1) (g : K F) (hg : g.val ∈ I F) :
    g ∈ denominator π m ↔ g.val ∈ U F ((m:ℤ)+1) (by omega) := by
  rw [denominator,Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hi := (indexHom_one_iff F _).mpr hg
    have hi' := congrArg Multiplicative.toAdd hi
    rw [map_mul,(indexHom_one_iff F b).mpr (U_le_I F ((m:ℤ)+1) (by omega) hb),mul_one,indexHom_zpow π hπ] at hi'
    change z * 3 = 0 at hi'
    have hz : z = 0 := by omega
    rw [hz,zpow_zero,one_mul]
    exact hb
  · exact fun h => ⟨1,one_mem _,g,h,one_mul _⟩

theorem degreeMod_surjective (hπ : ord F (π:F) = 1) :
    Function.Surjective (degreeMod F) := by
  intro x
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective x.toAdd
  have hs : HasShift F z (shift π ^ z) := by simpa using (shift_layer π hπ).zpow z
  refine ⟨⟨_,z,hs⟩,Multiplicative.toAdd.injective ?_⟩
  change (↑(unitOrder F (Matrix.GeneralLinearGroup.det (shift π ^ z))) : ZMod 3) = x.toAdd
  rwa [hs.order]

theorem degree_index (hπ : ord F (π:F) = 1) : (degreeMod F).ker.index = 3 := by
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr (degreeMod_surjective π hπ),
    Nat.card_congr Subgroup.topEquiv.toEquiv]
  exact Nat.card_zmod 3

theorem degreeMod_decomposition (hπ : ord F (π:F) = 1) :
    (degreeMod F).ker = denominator π m ⊔ (I F).subgroupOf (K F) := by
  rw [degreeMod_kernel π hπ,denominator,sup_assoc,sup_eq_right.mpr
    (show (U F ((m:ℤ)+1) (by omega)).subgroupOf (K F) ≤ (I F).subgroupOf (K F)
      from fun _ h => U_le_I F _ (by omega) h)]

theorem denominator_index (hπ : ord F (π:F) = 1) (H : Subgroup (Group3 F)) (hH : H ≤ I F) :
    (denominator π m).relIndex (H.subgroupOf (K F)) =
      (U F ((m:ℤ)+1) (by omega)).relIndex H := by
  rw [← Subgroup.relIndex_subgroupOf (H := U F ((m:ℤ)+1) (by omega)) (hH.trans (I_le_K F))]
  unfold Subgroup.relIndex
  congr 1
  ext g
  exact denominator_I π m hπ g.val (hH g.property)

theorem card_Kbar (hπ : ord F (π:F) = 1) :
    Nat.card (Kbar π m) = 3 * (residueCard F - 1)^3 * residueCard F ^ (3*m) := by
  have hd : denominator π m ≤ (degreeMod F).ker := by
    rw [degreeMod_decomposition π m hπ]
    exact le_sup_left
  change Nat.card ((K F) ⧸ denominator π m) = _
  rw [← Subgroup.index_eq_card,← Subgroup.relIndex_mul_index hd,degree_index π hπ,
    degreeMod_decomposition π m hπ,Subgroup.relIndex_sup_left,denominator_index π m hπ _ le_rfl,
    index_U]
  ring

theorem finite_Kbar (hπ : ord F (π:F) = 1) : Finite (Kbar π m) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_Kbar π m hπ]
  have hq := one_lt_residueCard F
  have hq' : 0 < residueCard F - 1 := by omega
  have hq'' : 0 < residueCard F := by omega
  positivity

variable (hm : 0 < m)

def Hbar : Subgroup (Kbar π m) :=
  ((U F (m:ℤ) (by omega)).subgroupOf (K F)).map (project π m)

theorem project_surjective : Function.Surjective (project π m) :=
  QuotientGroup.mk'_surjective _

instance Hbar_normal : (Hbar π m hm).Normal :=
  Subgroup.Normal.map inferInstance _ (project_surjective π m)

theorem card_Hbar (hπ : ord F (π:F) = 1) : Nat.card (Hbar π m hm) = residueCard F ^ 3 := by
  rw [Hbar,← Subgroup.relIndex_ker,project,QuotientGroup.ker_mk',
    denominator_index π m hπ _ (U_le_I F _ _),index_step]

def projectU : U F (m:ℤ) (by omega) →* Hbar π m hm :=
  ((project π m).comp (Subgroup.inclusion (U_le_K F (m:ℤ) (by omega)))).codRestrict
    (Hbar π m hm) (fun g => ⟨⟨g.val,U_le_K F _ _ g.property⟩,g.property,rfl⟩)

theorem projectU_surjective : Function.Surjective (projectU π m hm) := by
  rintro ⟨_,g,hg,rfl⟩
  exact ⟨⟨g.val,hg⟩,rfl⟩

theorem projectU_ker (hπ : ord F (π:F) = 1) :
    (projectU π m hm).ker = (U F ((m:ℤ)+1) (by omega)).subgroupOf (U F (m:ℤ) (by omega)) := by
  ext g
  rw [MonoidHom.mem_ker,← Subtype.val_injective.eq_iff]
  change QuotientGroup.mk' (denominator π m) ⟨g.val,U_le_K F _ _ g.property⟩ = 1 ↔ _
  rw [← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  exact denominator_I π m hπ _ (U_le_I F _ _ g.property)

end
end GL3LLC.IwahoriNormalizer
