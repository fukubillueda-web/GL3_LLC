import GL3LLC.AutomorphicCharacterModel
import GL3LLC.IwahoriTopology

/-!
# Compactness modulo the center for adapted cubic types

Multiplication by a central scalar can move the field factor of an
adapted type into one of the three valuation classes of orders 0, 1, 2.
The resulting matrices and their inverses lie in two fixed compact
Iwahori layers. Their joint bounds define a compact set in the topology
on the group of units, independently of the parity of the level.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AdaptedCompact

open AutomorphicCubic CubicIwahoriBasis GodementJacquet Section17IwahoriPowers
open IwahoriUnits IwahoriTopology

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem hausdorff : T2Space F := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  infer_instance

/-- Simultaneous bounds on a matrix and its inverse in the Iwahori chain. -/
def bounded (r s : ℤ) : Set (Group3 F) :=
  {k | InIwahoriPower F r k.val ∧ InIwahoriPower F s (k⁻¹).val}

/-- The simultaneous bounds describe a closed graph of mutual inverses
inside the product of two compact matrix layers. -/
theorem isCompact_bounded (r s : ℤ) : IsCompact (bounded F r s) := by
  haveI := hausdorff F
  let C : Set (Mat F × Mat F) :=
    ({X | InIwahoriPower F r X} ×ˢ {Y | InIwahoriPower F s Y}) ∩
      ({p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1})
  have hc : IsCompact C :=
    ((isCompact_layer F r).prod (isCompact_layer F s)).inter_right
      ((isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
        (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const))
  let f : C → Group3 F := fun p => ⟨p.val.1, p.val.2, p.property.2.1, p.property.2.2⟩
  have hf : Continuous f := Units.continuous_iff.mpr
    ⟨continuous_fst.comp continuous_subtype_val, continuous_snd.comp continuous_subtype_val⟩
  have he : bounded F r s = Set.range f := by
    ext k
    constructor
    · intro hk
      exact ⟨⟨(k.val, (k⁻¹).val), hk, k.val_inv, k.inv_val⟩, Units.ext rfl⟩
    · rintro ⟨p, rfl⟩
      exact p.property.1
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  exact he.symm ▸ isCompact_range hf

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

include hdeg hres in
/-- A scalar changes the field order by a multiple of three. Choose it
so the remaining factor has order between zero and two. -/
theorem scale_field (x : Eˣ) :
    ∃ (t : Fˣ) (y : Eˣ), x = Units.map (algebraMap F E).toMonoidHom t * y ∧
      (y : E) ∈ lattice E 0 ∧ (↑y⁻¹ : E) ∈ lattice E (-2) := by
  have he := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hdeg, hres, mul_one] at he
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr x.ne_zero)
  obtain ⟨a, ha⟩ := exists_ord_eq F (n / 3)
  let t := Units.mk0 a ((ord_ne_top_iff F).mp (by rw [ha]; simp))
  let y := (Units.map (algebraMap F E).toMonoidHom t)⁻¹ * x
  have hy : ord E (y : E) = ((n % 3 : ℤ) : WithTop ℤ) := by
    unfold y
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
    change ord E ((algebraMap F E a)⁻¹ * (x : E)) = _
    rw [ord_mul, ord_inv,
      ord_algebraMap, ha, ← hn, ← he, ← WithTop.coe_nsmul,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, WithTop.coe_eq_coe,
      nsmul_eq_mul, Int.emod_def]
    omega
  refine ⟨t, y, (mul_inv_cancel_left _ x).symm, ?_, ?_⟩
  · rw [mem_lattice, hy, WithTop.coe_le_coe]
    omega
  · rw [mem_lattice, Units.val_inv_eq_inv_val, ord_inv, hy,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_le_coe]
    omega

/-- Scalar multiplication through the embedded field is scalar multiplication
in the matrix algebra. -/
theorem embUnit_scalar (t : Fˣ) :
    embUnit F E hdeg hres pi hpi (Units.map (algebraMap F E).toMonoidHom t) =
      Units.map (algebraMap F (Mat F)).toMonoidHom t := by
  apply Units.ext
  exact (emb F E hdeg hres pi hpi).commutes (t : F)

/-- A field multiplier followed by an element of any positive layer is
central times an element of the same compact set. -/
theorem scale_product (x : Eˣ) (u : Group3 F) (hu : u ∈ U F 1 (by decide)) :
    ∃ t : Fˣ, ∃ k ∈ bounded F 0 (-2),
      embUnit F E hdeg hres pi hpi x * u = Units.map (algebraMap F (Mat F)).toMonoidHom t * k := by
  obtain ⟨t, y, rfl, hy, hyi⟩ := scale_field F E hdeg hres x
  let b := embUnit F E hdeg hres pi hpi y
  have hb : InIwahoriPower F 0 b.val := (emb_mem_iff F E hdeg hres pi hpi _ _).mpr hy
  have hbi : InIwahoriPower F (-2) (b⁻¹).val := by
    unfold b
    rw [← map_inv, embUnit_val, emb_mem_iff]
    exact hyi
  have hu' := order_of_sub_one F (by decide : (0 : ℤ) < 1) ((mem_U F _ _ u).mp hu)
  have hui := order_of_sub_one F (by decide : (0 : ℤ) < 1)
    ((mem_U F _ _ u⁻¹).mp ((U F _ _).inv_mem hu))
  refine ⟨t, b * u, ⟨?_, ?_⟩, ?_⟩
  · simpa only [zero_add, Units.val_mul] using IwahoriTraceDual.mul_mem F hb hu'
  · rw [mul_inv_rev, Units.val_mul]
    simpa only [zero_add] using IwahoriTraceDual.mul_mem F hui hbi
  · rw [map_mul, embUnit_scalar, mul_assoc]

variable (ψ : LocalAddCharData F) (m : ℕ) (hm : 0 < m) (β : E) (ξ : ContinuousQuasiChar E)
  (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)

include hm htype in
/-- Both parity cases of the adapted model factor through the embedded
field group and the first positive Iwahori layer. -/
theorem exists_product (g : Group3 F) (hg : g ∈ I) :
    ∃ (x : Eˣ) (u : Group3 F), u ∈ U F 1 (by decide) ∧
      g = embUnit F E hdeg hres pi hpi x * u := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨h, he⟩ := he
    obtain ⟨x, u, hu, hx⟩ := (htype.2.2 h (by omega) (by omega)).1 g hg
    exact ⟨x, u, U_antitone F _ _ (by omega) (IwahoriPlane.K_le_U F _ _ _ _ hu),
      Units.ext hx⟩
  · obtain ⟨x, u, hu, hx⟩ := (htype.2.1 ho).1 g hg
    exact ⟨x, u, U_antitone F _ _ (by omega) hu, Units.ext hx⟩

include hm htype in
/-- Compactness modulo the center for the subgroup of an adapted cubic
type. The same compact set works for every level and every adapted type. -/
theorem compact_mod_center :
    ∃ C : Set (Group3 F), IsCompact C ∧ ∀ g ∈ I, ∃ t : Fˣ, ∃ k ∈ C,
      g = Units.map (algebraMap F (Mat F)).toMonoidHom t * k := by
  refine ⟨bounded F 0 (-2), isCompact_bounded F 0 (-2), ?_⟩
  intro g hg
  obtain ⟨x, u, hu, rfl⟩ :=
    exists_product F E hdeg hres pi hpi ψ m hm β ξ I χ htype g hg
  exact scale_product F E hdeg hres pi hpi x u hu

end GL3LLC.AdaptedCompact
