import GL3LLC.IwahoriQuotient
import GL3LLC.AdaptedSubgroups

/-!
# The index of the cubic field layer in the Iwahori normalizer

The embedded field supplies every integral shift. Inside the Iwahori
subgroup the field layer contributes exactly the quotient of the field
units by their depth-j filtration.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open AutomorphicCubic GodementJacquet Section17IwahoriPowers IwahoriUnits CubicIwahoriBasis

noncomputable section

private theorem relIndex_representatives {G : Type} [Group G]
    (A B C : Subgroup G) (hle : B ≤ C)
    (hr : ∀ c ∈ C, ∃ b ∈ B, b⁻¹ * c ∈ A) :
    A.relIndex C = A.relIndex B := by
  symm
  let f : B →* C := Subgroup.inclusion hle
  have key (x y : B) :
      QuotientGroup.leftRel (A.subgroupOf B) x y ↔
      QuotientGroup.leftRel (A.subgroupOf C) (f x) (f y) := by
    rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply]
    rfl
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' f fun x y => (key x y).mp) ⟨?_, ?_⟩)
  · simp_rw [← Quotient.eq''] at key
    refine Quotient.ind' fun x => ?_
    refine Quotient.ind' fun y => ?_
    exact (key x y).mpr
  · refine Quotient.ind' fun x => ?_
    obtain ⟨b,hb,h⟩ := hr x x.property
    refine ⟨QuotientGroup.mk (⟨b,hb⟩ : B), ?_⟩
    change (QuotientGroup.mk (f ⟨b,hb⟩) : C ⧸ A.subgroupOf C) = QuotientGroup.mk x
    exact QuotientGroup.eq.mpr h

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (j : ℕ) (hj : 0 < j)

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "J₃" => fieldLayer F E hdeg hres pi hpi j hj
local notation "U₃" => U F (j : ℤ) (Int.natCast_pos.mpr hj)

theorem embUnit_shift (t : Eˣ) : HasShift F (unitOrder E t) (e₃ t) := by
  constructor
  · rw [embUnit_val, emb_mem_iff, mem_lattice, ord_coe_eq_unitOrder]
  · rw [← map_inv, embUnit_val, emb_mem_iff, mem_lattice, ord_coe_eq_unitOrder, order_inv]

theorem embUnit_mem_I_iff (t : Eˣ) : e₃ t ∈ I F ↔ t ∈ unitGroup E := by
  have ht := embUnit_shift F E hdeg hres pi hpi t
  rw [mem_I,mem_unitGroup_iff_ord_eq_zero,ord_coe_eq_unitOrder]
  constructor
  · intro h
    rw [← ht.order, h.order]
    rfl
  · intro h
    have he : unitOrder E t = 0 := WithTop.coe_injective h
    rwa [he] at ht

theorem fieldLayer_le_K : J₃ ≤ K F := by
  rintro _ ⟨t,u,hu,rfl⟩
  exact (K F).mul_mem ⟨_,embUnit_shift F E hdeg hres pi hpi t⟩ (U_le_K F _ _ hu)

theorem fieldLayer_index_I : (J₃).relIndex (K F) = (J₃).relIndex (I F) := by
  let t : Eˣ := Units.mk0 (pi : E) ((ord_ne_top_iff E).mp (by rw [ord_uniformizer E hpi]; simp))
  have ht : unitOrder E t = 1 := WithTop.coe_injective (by
    rw [← ord_coe_eq_unitOrder]
    exact ord_uniformizer E hpi)
  apply relIndex_representatives _ _ _ (I_le_K F)
  intro g hg
  obtain ⟨r,hr⟩ := (mem_K F g).mp hg
  have he := (embUnit_shift F E hdeg hres pi hpi t).zpow r
  rw [ht,mul_one] at he
  refine ⟨g * (e₃ t ^ r)⁻¹, ?_, ?_⟩
  · exact (mem_I F _).mpr (by simpa using hr.mul he.inv)
  · rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact (J₃).zpow_mem (field_mem_layer F E hdeg hres pi hpi j hj t) _

theorem fieldLayer_unit_index :
    (U₃).relIndex (J₃ ⊓ I F) = (residueCard F - 1) * residueCard F ^ (j - 1) := by
  have hle : (unitGroup E).map e₃ ≤ J₃ ⊓ I F := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨field_mem_layer F E hdeg hres pi hpi j hj t,
      (embUnit_mem_I_iff F E hdeg hres pi hpi t).mpr ht⟩
  have he : (U₃).comap e₃ = unitFiltration E j := by
    ext t
    exact IwahoriPlaneField.embUnit_mem_U_iff F E hdeg hres pi hpi j hj t
  rw [relIndex_representatives U₃ _ _ hle, ← Subgroup.relIndex_comap, he]
  · rw [← residueCard_eq_of_residueDegree_eq_one F E hres]
    have hsub : (unitFiltration E j).subgroupOf (unitFiltration E 0) =
        unitFiltrationInside E (Nat.zero_le j) := by
      ext u
      exact (mem_unitFiltrationInside E _ u).symm
    rw [Subgroup.relIndex, ← unitFiltration_zero, hsub]
    exact unitFiltrationQuotient_card_zero E hj
  · rintro _ ⟨⟨t,u,hu,rfl⟩,hi⟩
    have ht : t ∈ unitGroup E := (embUnit_mem_I_iff F E hdeg hres pi hpi t).mp
      (((I F).mul_mem_cancel_right (U_le_I F _ _ hu)).mp hi)
    exact ⟨e₃ t,⟨t,ht,rfl⟩,by simpa only [inv_mul_cancel_left] using hu⟩

theorem fieldLayer_index :
    (J₃).relIndex (K F) = (residueCard F - 1)^2 * residueCard F ^ (2*j-2) := by
  rw [fieldLayer_index_I F E hdeg hres pi hpi j hj]
  have hq := one_lt_residueCard F
  have hq' : 0 < residueCard F - 1 := by omega
  have hq'' : 0 < residueCard F := by omega
  have hi := Subgroup.relIndex_inf_mul_relIndex U₃ J₃ (I F)
  rw [inf_of_le_left (U_le_layer F E hdeg hres pi hpi j hj),
    fieldLayer_unit_index F E hdeg hres pi hpi j hj] at hi
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (residueCard F - 1) * residueCard F ^ (j-1)
    from by positivity)
  rw [hi]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  change (U F ((m:ℤ)+1) (by omega)).relIndex (I F) = _
  rw [index_U, show 2*m.succ-2 = 2*m by omega, Nat.succ_sub_one]
  ring

end
end GL3LLC.IwahoriNormalizer
