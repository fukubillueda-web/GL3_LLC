import GL3LLC.LocalGJTest

/-!
# Multiplicative cosets and scalar support

Each unit class has the same strictly positive finite Haar measure.
The inverse of a matrix supporting the coefficient belongs to the centre
times K. Intersecting that support with the inverse matrix lattice leaves
precisely the possible scalar levels n − M with n nonnegative.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.LocalUnram.GJ

open GodementJacquet RankThree
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable {M : ℕ}

def fiber (x : GM F M) : Set (Group3 F) := {g | g.val ∈ cell F x.val}

theorem mem_fiber (hm : 0 < M) (x : GM F M) (g : Group3 F) :
    g ∈ fiber F x ↔ ∃ k : K F, includeK F k = g ∧ reduce F M k = x := by
  rw [fiber, Set.mem_setOf_eq,unit_cell F hm]
  exact ⟨fun ⟨k,h,h'⟩ => ⟨k,Units.ext h,h'⟩,fun ⟨k,h,h'⟩ => ⟨k,congrArg Units.val h,h'⟩⟩

theorem in_fiber (k : K F) (M : ℕ) : includeK F k ∈ fiber F (reduce F M k) :=
  ⟨k.val,rfl,rfl⟩

theorem fiber_disjoint {x y : GM F M} (h : x ≠ y) : Disjoint (fiber F x) (fiber F y) :=
  Set.disjoint_left.mpr fun _ hu hv =>
    Set.disjoint_left.mp (cell_disjoint F (fun he => h (Units.ext he))) hu hv

theorem fiber_open (x : GM F M) : IsOpen (fiber F x) :=
  (cell_open F x.val).preimage Units.continuous_val

theorem fiber_compact (hm : 0 < M) (x : GM F M) : IsCompact (fiber F x) := by
  letI : CompactSpace (cell F x.val) := isCompact_iff_compactSpace.mp (cell_compact F x.val)
  have hn (X : cell F x.val) : X.val.det ≠ 0 := by
    obtain ⟨k,hk,_⟩ := (unit_cell F hm x X.val).mp X.property
    rw [← hk]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (includeK F k).isUnit).ne_zero
  let f := fun X => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hn X)
  have hf : Continuous f := by
    have h : Continuous (fun X : cell F x.val => X.val) := continuous_subtype_val
    refine Units.continuous_iff.mpr ⟨h,?_⟩
    simp only [Matrix.GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
    exact (h.matrix_det.inv₀ hn).smul h.matrix_adjugate
  have he : fiber F x = Set.range f := by
    ext g
    constructor
    · exact fun hg => ⟨⟨g.val,hg⟩,Units.ext rfl⟩
    · rintro ⟨X,rfl⟩
      exact X.property
  rw [he]
  exact isCompact_range hf

theorem fiber_translate (hm : 0 < M) (k : K F) :
    fiber F (reduce F M k) = (fun g => (includeK F k)⁻¹ * g) ⁻¹' fiber F (1 : GM F M) := by
  ext g
  rw [Set.mem_preimage,mem_fiber F hm,mem_fiber F hm]
  constructor
  · rintro ⟨a,rfl,ha⟩
    exact ⟨k⁻¹*a,by simp,by simp [ha]⟩
  · rintro ⟨a,ha,ha'⟩
    exact ⟨k*a,by rw [map_mul,ha,mul_inv_cancel_left],by simp [ha']⟩

section Haar

variable [MeasurableSpace (Group3 F)] [BorelSpace (Group3 F)]
  (dg : Measure (Group3 F)) [dg.IsHaarMeasure]

theorem fiber_volume (hm : 0 < M) (x : GM F M) :
    dg (fiber F x) = dg (fiber F (1 : GM F M)) := by
  obtain ⟨k,rfl⟩ := reduce_onto F hm x
  rw [fiber_translate F hm,measure_preimage_mul]

omit [BorelSpace (Group3 F)] in
theorem fiber_nonzero (hm : 0 < M) :
    (dg.real (fiber F (1 : GM F M)) : ℂ) ≠ 0 := by
  have hp : 0 < dg (fiber F (1 : GM F M)) :=
    (fiber_open F _).measure_pos dg ⟨1,(mem_fiber F hm _ _).mpr ⟨1,map_one _,map_one _⟩⟩
  exact Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos hp.ne' (fiber_compact F hm _).measure_ne_top).ne'

/-- Integrate a function supported on a translate of K and constant
on the translates of the congruence kernel. -/
theorem integrate_cosets (hm : 0 < M) (z : Group3 F) (f : Group3 F → ℂ)
    (v : GM F M → ℂ)
    (hv : ∀ k : K F, f (z * includeK F k) = v (reduce F M k))
    (hc : ∀ g, f g ≠ 0 → ∃ k : K F, g = z * includeK F k) :
    Integrable f dg ∧ (∫ g, f g ∂dg) = (dg.real (fiber F (1 : GM F M)) : ℂ) * ∑ x, v x := by
  let S := fun x : GM F M => (fun g => z⁻¹ * g) ⁻¹' fiber F x
  refine integrate_partition dg S (fiber F (1 : GM F M)) f v
    (fun x => ((fiber_open F x).preimage (continuous_const.mul continuous_id)).measurableSet)
    (fiber_compact F hm _).measure_ne_top
    (fun x => (measure_preimage_mul dg z⁻¹ (fiber F x)).trans (fiber_volume F dg hm x))
    (fun _ _ h => Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (fiber_disjoint F h) hx hy) ?_ ?_
  · intro x g hg
    obtain ⟨k,hk,rfl⟩ := (mem_fiber F hm x (z⁻¹ * g)).mp hg
    exact (congrArg f (show g = z * includeK F k by rw [hk,mul_inv_cancel_left])).trans (hv k)
  · intro g hg
    obtain ⟨k,rfl⟩ := hc g hg
    exact ⟨reduce F M k,by simpa [S] using in_fiber F k M⟩

end Haar

theorem ord_det_K (k : K F) : ord F (includeK F k).val.det = 0 := by
  have h (a : K F) : 0 ≤ ord F (includeK F a).val.det := by
    change 0 ≤ ord F (embed F a.val).det
    rw [embed,← RingHom.map_det,ord_nonneg_iff_mem_integer]
    exact a.val.det.property
  refine le_antisymm ?_ (h k)
  apply (le_add_of_nonneg_right (h k⁻¹)).trans_eq
  rw [← ord_mul,← Matrix.det_mul,← Units.val_mul,← map_mul,mul_inv_cancel,map_one]
  simp

theorem scalar_mem {t : Fˣ} (ht : ord F (t:F) = 0) :
    ∃ k : K F, includeK F k = scalar F t := by
  have h (u : Fˣ) (hu : ord F (u:F) = 0) : (scalar F u).val ∈ box F 0 := by
    change algebraMap F (Mat F) (u:F) ∈ box F 0
    rw [Algebra.algebraMap_eq_smul_one]
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mem_lattice]
    split <;> simp [hu]
  obtain ⟨A,hA⟩ := box_lift F (h t ht)
  obtain ⟨B,hB⟩ := box_lift F (h t⁻¹ (by rw [Units.val_inv_eq_inv_val,ord_inv,ht,neg_zero]))
  have hAB : A * B = 1 := by
    apply embed_injective F
    rw [map_mul,hA,hB,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,map_one,Units.val_one]
  have hBA : B * A = 1 := by
    apply embed_injective F
    rw [map_mul,hA,hB,← Units.val_mul,← map_mul,inv_mul_cancel,map_one,map_one,Units.val_one]
  exact ⟨⟨A,B,hAB,hBA⟩,Units.ext hA⟩

def index (M n : ℕ) : ℤ := 3 * ((n:ℤ)-M)

theorem index_injective (M : ℕ) : Function.Injective (index M) := by
  intro i j h
  unfold index at h
  omega

variable (π : Fˣ) (hπ : ord F (π:F) = 1)

include hπ in
theorem scaled_ord (M n : ℕ) (k : K F) :
    ord F (scalar F (scale F π M n) * includeK F k).val.det = ↑(index M n) := by
  rw [scalar_mul,Matrix.det_smul,Fintype.card_fin,ord_mul,ord_pow,scale_ord F π hπ,
    ord_det_K,add_zero,← WithTop.coe_nsmul,nsmul_eq_mul]
  rfl

include hπ in
theorem scaled_cover (g : Group3 F) (hg : g.val ∈ box F (-(M:ℤ)))
    (hs : ∃ (u : Fˣ) (k : K F), g⁻¹ = scalar F u * includeK F k) :
    ∃ (n : ℕ) (k : K F), g = scalar F (scale F π M n) * includeK F k := by
  obtain ⟨u,k,hu⟩ := hs
  have he : g = scalar F u⁻¹ * includeK F k⁻¹ := by
    rw [scalar_commute,map_inv,map_inv,← mul_inv_rev,← hu,inv_inv]
  have ha : (u⁻¹ : Fˣ).val ∈ lattice F (-(M:ℤ)) := by
    have hb : g.val * (includeK F k).val ∈ box F (-(M:ℤ) + 0) :=
      box_mul F hg (embed_mem F k.val)
    rw [← Units.val_mul,he,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one,add_zero] at hb
    have h00 := hb 0 0
    change algebraMap F (Mat F) ((u⁻¹ : Fˣ) : F) 0 0 ∈ _ at h00
    simpa [Algebra.algebraMap_eq_smul_one] using h00
  obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr (u⁻¹).ne_zero)
  rw [mem_lattice,← hm,WithTop.coe_le_coe] at ha
  let n := (m + M).toNat
  have hn : (n:ℤ)-M = m := by unfold n; omega
  have ht : ord F ((u⁻¹ / scale F π M n : Fˣ) : F) = 0 := by
    rw [Units.val_div_eq_div_val,ord_div,scale_ord F π hπ,hn,← hm,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub,sub_self,WithTop.coe_zero]
  obtain ⟨a,ha⟩ := scalar_mem F ht
  exact ⟨n,a*k⁻¹,by rw [he,map_mul,ha,← mul_assoc,← map_mul,mul_div_cancel]⟩

end
end GL3LLC.LocalUnram.GJ
