import GL3LLC.IwahoriBruhat
import GL3LLC.IwahoriMonomial
import GL3LLC.IwahoriQuotient

/-!
# The normalizer of the standard Iwahori order

For a monomial matrix preserving the order under conjugation, the three
first-degree off-diagonal entries force the column shifts to agree.
Affine Bruhat decomposition then identifies the full normalizer. Its
central quotient is covered by finitely many compact cosets.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits IwahoriTopology

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- For the reverse critical cycle, a degree-one matrix unit cannot
decrease its degree under a monomial conjugation preserving the order.
Indeed its image is off the diagonal, so has positive degree. -/
private theorem monomial_preserves_order (g : Group3 F) (hg : IsMonomial g)
    (h : ∀ X : Mat F, InIwahoriPower F 0 X →
      InIwahoriPower F 0 (g.val * X * (g⁻¹).val)) : g ∈ K F := by
  obtain ⟨σ,u,hu⟩ := hg
  refine ⟨columnShift F σ u 0, monomial_hasShift F σ u g hu _
    (critical_cycle (-1) (by decide) _ ?_)⟩
  intro i j hij
  unfold IsCritical at hij
  have hne : σ j ≠ σ i := σ.injective.ne (by omega)
  obtain ⟨x,hx⟩ := exists_ord_eq F (entryDepth 0 j i)
  have hm : x ∈ lattice F (entryDepth 0 j i) := by rw [mem_lattice,hx]
  have hk := h _ (IwahoriTraceDual.single_mem F j i hm) (σ j) (σ i)
  rw [monomial_conjugate_single σ u g hu, Matrix.single_apply_same, mem_lattice, ord_mul,
    ord_mul, ord_coe_eq_unitOrder, ord_coe_eq_unitOrder, order_inv, hx,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hk
  unfold entryDepth at hk
  unfold columnShift
  omega

/-- In rank three even inclusion of the conjugated Iwahori order in
the original order forces the conjugating matrix to be a shift. -/
theorem mem_K_of_preserves_order (g : Group3 F)
    (h : ∀ X : Mat F, InIwahoriPower F 0 X →
      InIwahoriPower F 0 (g.val * X * (g⁻¹).val)) : g ∈ K F := by
  obtain ⟨a,ha,b,hb,hm⟩ := bruhat F g
  have hk : a*g*b ∈ K F := by
    apply monomial_preserves_order F _ hm
    intro X hX
    have h' := ((mem_I F a).mp ha).conj (h _ (((mem_I F b).mp hb).conj hX))
    simpa only [Units.val_mul, mul_inv_rev, mul_assoc] using h'
  have he := (K F).mul_mem ((K F).inv_mem (I_le_K F ha))
    ((K F).mul_mem hk ((K F).inv_mem (I_le_K F hb)))
  simpa only [mul_inv_cancel_right, inv_mul_cancel_left] using he

/-- The lattice-chain shift subgroup is exactly the normalizer
of the standard Iwahori order. -/
theorem mem_K_iff_normalizes (g : Group3 F) :
    g ∈ K F ↔ ∀ X : Mat F, InIwahoriPower F 0 X ↔
      InIwahoriPower F 0 (g.val * X * (g⁻¹).val) := by
  constructor
  · rintro ⟨r,hr⟩ X
    refine ⟨fun hX => hr.conj hX, fun hX => ?_⟩
    simpa only [inv_inv, ← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_right]
      using hr.inv.conj hX
  · exact fun h => mem_K_of_preserves_order F g fun X => (h X).mp

theorem isOpen_K : IsOpen (K F : Set (Group3 F)) :=
  Subgroup.isOpen_mono (U_le_K F 1 (by decide)) (isOpen_U F 1 (by decide))

/-- The quotient by the powers of a scalar uniformizer and the first
positive layer is finite. Representatives times that layer therefore
give a compact set covering the normalizer modulo the center. -/
theorem compact_mod_center_K :
    ∃ C : Set (Group3 F), IsCompact C ∧ ∀ g ∈ K F, ∃ t : Fˣ, ∃ k ∈ C,
      g = scalars F t * k := by
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let π := Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx]))
  letI := finite_Kbar π 0 hx
  choose r hr using project_surjective π 0
  let H : Set (Group3 F) := U F 1 (by decide)
  let C := ⋃ q : Kbar π 0, (fun u : Group3 F => u * (r q).val) '' H
  have hc : IsCompact C := isCompact_iUnion fun q =>
    (isCompact_U F 1 (by decide)).image (continuous_id.mul continuous_const)
  refine ⟨C,hc,?_⟩
  intro g hg
  let a : K F := ⟨g,hg⟩
  let q := project π 0 a
  have h : a * (r q)⁻¹ ∈ denominator π 0 := by
    rw [← QuotientGroup.ker_mk' (denominator π 0), MonoidHom.mem_ker]
    change project π 0 (a * (r q)⁻¹) = 1
    rw [map_mul,map_inv,hr,mul_inv_cancel]
  rw [denominator, Subgroup.mem_sup_of_normal_left] at h
  obtain ⟨s,hs,u,hu,he⟩ := h
  obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
  have hu' : u.val ∈ H := by
    rw [Subgroup.mem_subgroupOf] at hu
    simpa only [H, SetLike.mem_coe, Nat.cast_zero, zero_add] using hu
  refine ⟨π ^ z, u.val * (r q).val, Set.mem_iUnion.mpr ⟨q,u.val,hu',rfl⟩, ?_⟩
  have he' := mul_inv_eq_iff_eq_mul.mp he.symm
  rw [← map_zpow, mul_assoc] at he'
  exact congrArg Subtype.val he'

end GL3LLC.IwahoriNormalizer
