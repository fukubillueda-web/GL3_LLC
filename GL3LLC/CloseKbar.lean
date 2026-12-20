import GL3LLC.CloseNormalizer
import GL3LLC.CloseIwahoriDigit
import GL3LLC.IwahoriBlockCount
import GL3LLC.FiniteIrrepTransport

/-!
# The central and last-layer quotients over close fields

The isomorphism of the normalizer quotients respects corresponding
scalars and in particular the marked generators of the discrete central
subgroups. It also matches the images of the last positive layers.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet Section17IwahoriPowers IwahoriNormalizer IwahoriUnits
noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} {C : Proximity F L n}

theorem paired_scalar {x : Fˣ} {y : Lˣ} (h : C.Rel x y) :
    C.Paired (scalarK F x) (scalarK L y) := by
  have he := C.rel_ord h
  rw [ord_coe_eq_unitOrder,ord_coe_eq_unitOrder,WithTop.coe_eq_coe] at he
  refine ⟨3 * unitOrder F x,scalar_shift x,?_,?_⟩
  · rw [he]; exact scalar_shift y
  obtain ⟨d,u,v,hu,hv,hx,hy,hv'⟩ := h
  have hd : unitOrder F x = d := by
    have hu' : ord F (u:F) = 0 := by
      have hn := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu
      have hnu : (u:F) ∉ lattice F 1 := by rwa [← residueMap_eq_zero_iff]
      rw [mem_lattice,not_le] at hnu
      have hlo := (ord_nonneg_iff_mem_integer F _).mpr u.property
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hnu)
      rw [← ha,← WithTop.coe_zero,WithTop.coe_eq_coe]
      rw [← ha,← WithTop.coe_zero,WithTop.coe_le_coe] at hlo
      rw [← ha,WithTop.coe_lt_coe] at hnu
      omega
    apply WithTop.coe_injective
    rw [← ord_coe_eq_unitOrder,hx,ord_mul,hu',add_zero,ord_zpow,C.ord_left]
    cases d with
    | ofNat i => simp
    | negSucc i => rw [negSucc_zsmul]; simp [Int.negSucc_eq]
  intro i j
  change C.Entry _ (algebraMap F (Mat F) (x:F) i j) (algebraMap L (Mat L) (y:L) i j)
  rw [Matrix.algebraMap_matrix_apply,Matrix.algebraMap_matrix_apply]
  split_ifs with hij
  · subst j
    rw [Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,
      show entryDepth (3 * unitOrder F x) i i = d by unfold entryDepth; omega]
    exact ⟨u,v,hx,hy,hv'⟩
  · exact Entry.zero _ _

theorem paired_uniformizer (C : Proximity F L n) :
    C.Paired (scalarK F C.leftUnit) (scalarK L C.rightUnit) :=
  paired_scalar C.rel_uniformizer

theorem paired_shift (C : Proximity F L n) :
    C.Paired ⟨shift C.leftUnit,1,shift_layer _ C.ord_leftUnit⟩
      ⟨shift C.rightUnit,1,shift_layer _ C.ord_rightUnit⟩ :=
  ⟨1,shift_layer _ C.ord_leftUnit,shift_layer _ C.ord_rightUnit,C.layer_shift⟩

theorem denominator_iff (π : Fˣ) (m : ℕ) (g : K F) :
    g ∈ denominator π m ↔ ∃ z : ℤ,
      ((scalarK F π ^ z)⁻¹ * g).val ∈ U F ((m:ℤ)+1) (by omega) := by
  rw [denominator,Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨s,hs,b,hb,rfl⟩
    obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
    exact ⟨z,by rw [inv_mul_cancel_left]; exact hb⟩
  · rintro ⟨z,hz⟩
    exact ⟨scalarK F π ^ z,Subgroup.mem_zpowers_iff.mpr ⟨z,rfl⟩,
      (scalarK F π ^ z)⁻¹ * g,hz,mul_inv_cancel_left _ _⟩

variable (m : ℕ) (hlim : m < 3*n)

include hlim in
theorem Paired.denominator_iff {g : K F} {k : K L} (h : C.Paired g k) :
    g ∈ denominator C.leftUnit m ↔ k ∈ denominator C.rightUnit m := by
  rw [Proximity.denominator_iff,Proximity.denominator_iff]
  exact exists_congr fun z => (((paired_uniformizer C).zpow z).inv.mul h).mem_U_iff _ _ (by omega)

include hlim in
theorem Paired.project_one_iff {g : K F} {k : K L} (h : C.Paired g k) :
    project C.leftUnit m g = 1 ↔ project C.rightUnit m k = 1 := by
  rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker,project,project,
    QuotientGroup.ker_mk',QuotientGroup.ker_mk']
  exact h.denominator_iff m hlim

variable (C)

def barEquiv : Kbar C.leftUnit m ≃* Kbar C.rightUnit m :=
  (C.normalizerRelation (by omega)).mapEquiv _ _
    (project_surjective _ m) (project_surjective _ m) (fun h => Paired.project_one_iff m hlim h)

theorem barEquiv_apply {g : K F} {k : K L} (h : C.Paired g k) :
    C.barEquiv m hlim (project C.leftUnit m g) = project C.rightUnit m k :=
  (C.normalizerRelation (by omega)).mapEquiv_apply _ _ _ _ _ h

variable (hm : 0 < m)

theorem barEquiv_mem (x : Kbar C.leftUnit m) :
    x ∈ Hbar C.leftUnit m hm ↔ C.barEquiv m hlim x ∈ Hbar C.rightUnit m hm :=
  (C.normalizerRelation (by omega)).mapEquiv_mem_iff _ _
    (project_surjective _ m) (project_surjective _ m) (fun h => Paired.project_one_iff m hlim h)
    _ _ (fun h => Paired.mem_U_iff h (m:ℤ) (by omega) (by omega)) x

def lastEquiv : Hbar C.leftUnit m hm ≃* Hbar C.rightUnit m hm where
  toFun x := ⟨_,(C.barEquiv_mem m hlim hm x).mp x.property⟩
  invFun x := ⟨(C.barEquiv m hlim).symm x.val,
    (C.barEquiv_mem m hlim hm _).mpr (by rw [MulEquiv.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext ((C.barEquiv m hlim).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((C.barEquiv m hlim).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul (C.barEquiv m hlim) x.val y.val)

theorem lastEquiv_apply (x : U F (m:ℤ) (by omega)) (y : U L (m:ℤ) (by omega))
    (h : C.Layer 0 x.val.val y.val.val) :
    C.lastEquiv m hlim hm (projectU C.leftUnit m hm x) = projectU C.rightUnit m hm y := by
  apply Subtype.ext
  exact C.barEquiv_apply m hlim (g := ⟨x.val,U_le_K F _ _ x.property⟩)
    (k := ⟨y.val,U_le_K L _ _ y.property⟩)
    ⟨0,U_le_I F _ _ x.property,U_le_I L _ _ y.property,h⟩

end
end GL3LLC.CloseFields.Proximity
