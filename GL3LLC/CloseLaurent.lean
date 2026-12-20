import GL3LLC.CloseFieldData
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# The pointed comparison with a Laurent series field

The X-adic valuation on Laurent series over a finite field gives a locally
compact field. Its ring of integers is the power series ring, and the
Teichmüller representatives are the constant series. At levels up to the
valuation of three, composing the truncated DVR coordinates with this
description identifies both chosen uniformizers and both systems of lifts.

Use `open scoped GL3LLC.CloseFields` to activate the Laurent field instances.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries WithZero

namespace GL3LLC.CloseFields

noncomputable section

variable (k : Type) [Field k]

local notation "v" => (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)

scoped instance laurentValuativeRel : ValuativeRel k⸨X⸩ := .ofValuation v

local instance : (v).Compatible := Valuation.Compatible.ofValuation v

private theorem valuativeTopology : IsValuativeTopology k⸨X⸩ where
  mem_nhds_iff {s x} := by
    simp only [Set.image_add_left, Set.preimage_setOf_eq, Valued.mem_nhds]
    let e := ValuativeRel.ValueGroupWithZero.orderMonoidIso v
    apply e.unitsCongr.symm.exists_congr fun a ↦ ?_
    simp [-OrderMonoidIso.val_unitsCongr_symm_apply, OrderMonoidIso.unitsCongr_symm_apply,
      e.lt_symm_apply, e, ← Valuation.restrict_def, sub_eq_neg_add]

local instance laurentDiscrete : (v).IsRankOneDiscrete := by
  have he : PowerSeries.idealX k = IsDiscreteValuationRing.maximalIdeal k⟦X⟧ := by
    ext x
    change x ∈ (Ideal.span {PowerSeries.X} : Ideal k⟦X⟧) ↔ x ∈ IsLocalRing.maximalIdeal k⟦X⟧
    rw [PowerSeries.maximalIdeal_eq_span_X]
  rw [LaurentSeries.valuation_def, he]
  infer_instance

local instance laurentRankOne : (v).RankOne := Valuation.IsRankOneDiscrete.rankOne v
  (show (1 : NNReal) < 2 by norm_num)

private def powerSeriesValuedInteger : k⟦X⟧ ≃+* Valued.integer k⸨X⸩ := by
  let f := (HahnSeries.ofPowerSeries ℤ k).codRestrict (Valued.integer k⸨X⸩)
    (fun x => (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨x,rfl⟩)
  refine RingEquiv.ofBijective f ⟨fun _ _ he =>
    HahnSeries.ofPowerSeries_injective (congrArg Subtype.val he), ?_⟩
  intro y
  obtain ⟨x,hx⟩ := (LaurentSeries.val_le_one_iff_eq_coe k y.val).mp y.property
  exact ⟨x,Subtype.ext hx⟩

private theorem laurentLocallyCompact [Finite k] : LocallyCompactSpace k⸨X⸩ := by
  let e := (IsLocalRing.ResidueField.mapEquiv (powerSeriesValuedInteger k)).symm.trans
    PowerSeries.residueFieldOfPowerSeries
  have hres : Finite (Valued.ResidueField k⸨X⸩) := Finite.of_injective e e.injective
  have hdvr : IsDiscreteValuationRing (Valued.integer k⸨X⸩) :=
    inferInstanceAs (IsDiscreteValuationRing (v).valuationSubring)
  open scoped Valued in
  haveI : ProperSpace k⸨X⸩ :=
    Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
      ⟨inferInstance, hdvr, hres⟩
  infer_instance

scoped instance laurentLocalField [Finite k] : IsNonarchimedeanLocalField k⸨X⸩ where
  toIsValuativeTopology := valuativeTopology k
  toLocallyCompactSpace := laurentLocallyCompact k
  toIsNontrivial := (ValuativeRel.isNontrivial_iff_isNontrivial v).mpr inferInstance

private theorem integer_eq : Valued.integer k⸨X⸩ = ringOfIntegers k⸨X⸩ := by
  ext x
  change v x ≤ 1 ↔ ValuativeRel.valuation k⸨X⸩ x ≤ 1
  rw [← map_one v, ← map_one (ValuativeRel.valuation k⸨X⸩),
    ← Valuation.Compatible.vle_iff_le, ← Valuation.Compatible.vle_iff_le]

/-- The coefficientwise inclusion identifies power series with integral Laurent series. -/
def laurentIntegers : k⟦X⟧ ≃+* ringOfIntegers k⸨X⸩ :=
  (powerSeriesValuedInteger k).trans (RingEquiv.subringCongr (integer_eq k))

@[simp] theorem laurentIntegers_coe (x : k⟦X⟧) :
    (laurentIntegers k x : k⸨X⸩) = (x : k⸨X⸩) := rfl

scoped instance laurentCharP {p : ℕ} [CharP k p] : CharP k⸨X⸩ p :=
  charP_of_injective_ringHom (HahnSeries.C (Γ := ℤ) (R := k)).injective p

variable [Finite k]

def laurentUniformizer : ringOfIntegers k⸨X⸩ := laurentIntegers k PowerSeries.X

theorem laurentUniformizer_ord : ord k⸨X⸩ (laurentUniformizer k : k⸨X⸩) = 1 := by
  have he := IsLocalRing.map_ringEquiv_maximalIdeal (laurentIntegers k)
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton] at he
  exact ord_uniformizer _ (Valuation.isUniformizer_of_maximalIdeal_eq_span
    (ValuativeRel.valuation k⸨X⸩) (r := laurentUniformizer k) he.symm)

/-- Identify the residue field of the Laurent series field via constant series. -/
def laurentResidue : k ≃+* ResidueField k⸨X⸩ := by
  let f : k →+* ResidueField k⸨X⸩ :=
    (residueMap k⸨X⸩).comp ((laurentIntegers k).toRingHom.comp PowerSeries.C)
  let e := PowerSeries.residueFieldOfPowerSeries.symm.trans
    (IsLocalRing.ResidueField.mapEquiv (laurentIntegers k))
  exact RingEquiv.ofBijective f
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨f.injective,Nat.card_congr e.toEquiv⟩)

theorem laurentResidue_apply (z : k) :
    laurentResidue k z = residueMap k⸨X⸩ (laurentIntegers k (PowerSeries.C z)) := rfl

/-- The Teichmüller lift of a residue is exactly the corresponding constant series. -/
theorem laurent_teichmuller (z : k) :
    teichmuller k⸨X⸩ (laurentResidue k z) = laurentIntegers k (PowerSeries.C z) := by
  letI := Fintype.ofFinite k
  obtain ⟨p,hp,n,hprime,hq⟩ := FiniteField.card' k
  letI : Fact p.Prime := ⟨hprime⟩
  let a := teichmuller k⸨X⸩ (laurentResidue k z)
  let b := laurentIntegers k (PowerSeries.C z)
  have ha : a ^ Fintype.card k = a := by
    unfold a
    rw [← map_pow, ← map_pow, FiniteField.pow_card]
  have hb : b ^ Fintype.card k = b := by
    unfold b
    rw [← map_pow, ← map_pow, FiniteField.pow_card]
  -- Both lifts are Frobenius fixed. A nonzero difference of positive
  -- valuation would have strictly larger valuation after taking the qth power.
  have he : ((a : k⸨X⸩) - b) ^ Fintype.card k = (a : k⸨X⸩) - b := by
    rw [hq, sub_pow_char_pow, ← hq, ← Subring.coe_pow, ← Subring.coe_pow, ha, hb]
  have hm : (a : k⸨X⸩) - b ∈ lattice k⸨X⸩ 1 :=
    (residueMap_eq_residueMap_iff k⸨X⸩ a b).mp (residueMap_teichmuller k⸨X⸩ _)
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff k⸨X⸩).mpr hn)
  have hdpos : 0 < d := by
    rw [mem_lattice, ← hd, WithTop.coe_le_coe] at hm
    omega
  have ho := congrArg (ord k⸨X⸩) he
  rw [ord_pow, ← hd, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at ho
  exact (ne_of_gt (lt_mul_of_one_lt_left hdpos
    (show (1 : ℤ) < Fintype.card k by exact_mod_cast Fintype.one_lt_card))) ho

open TruncatedCorrection

/-- Passing to level `n` sends the ideal generated by `X^n` to the nth power
of the maximal ideal of the integer ring. -/
def laurentTrunc (n : ℕ) :
    (k⟦X⟧ ⧸ truncationIdeal k n) ≃+* Trunc k⸨X⸩ n := by
  have he := IsLocalRing.map_maximalIdeal_of_surjective (laurentIntegers k).toRingHom
    (laurentIntegers k).surjective
  apply Ideal.quotientEquiv _ _ (laurentIntegers k)
  rw [truncationIdeal, ← Ideal.span_singleton_pow, ← PowerSeries.maximalIdeal_eq_span_X,
    Ideal.map_pow]
  exact congrArg (· ^ n) he.symm

theorem laurentTrunc_mk (n : ℕ) (x : k⟦X⟧) :
    laurentTrunc k n (Ideal.Quotient.mk (truncationIdeal k n) x) =
      reduce k⸨X⸩ n (laurentIntegers k x) := rfl

open LocalCorrectionCharacter

variable (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (e : ℤ) (he : 0 < e)
  (h3 : ord F (3 : F) = (e : WithTop ℤ)) (n : ℕ) (hnpos : 0 < n) (hn : (n : ℤ) ≤ e)
  (π : ringOfIntegers F) (hπ : (ValuativeRel.valuation F).IsUniformizer (π : F))

/-- The pointed comparison with the Laurent series field over the residue field. -/
def laurentProximity : Proximity F (LaurentSeries (ResidueField F)) n where
  left := π
  right := laurentUniformizer (ResidueField F)
  ord_left := ord_uniformizer F hπ
  ord_right := laurentUniformizer_ord _
  iso := (truncatedDVREquiv F e he h3 n hnpos hn π hπ).trans (laurentTrunc (ResidueField F) n)
  uniformizer := by
    rw [RingEquiv.trans_apply, reduce, truncatedDVREquiv_uniformizer, laurentTrunc_mk]
    rfl

@[simp] theorem laurentProximity_left :
    (laurentProximity F e he h3 n hnpos hn π hπ).left = π := rfl

@[simp] theorem laurentProximity_right :
    ((laurentProximity F e he h3 n hnpos hn π hπ).right : LaurentSeries (ResidueField F)) =
      (PowerSeries.X : PowerSeries (ResidueField F)) := rfl

theorem laurentProximity_uniformizer :
    (laurentProximity F e he h3 n hnpos hn π hπ).iso (reduce F n π) =
      reduce (LaurentSeries (ResidueField F)) n (laurentUniformizer (ResidueField F)) :=
  (laurentProximity F e he h3 n hnpos hn π hπ).uniformizer

theorem laurentProximity_teichmuller (z : ResidueField F) :
    (laurentProximity F e he h3 n hnpos hn π hπ).iso (reduce F n (teichmuller F z)) =
      reduce (LaurentSeries (ResidueField F)) n
        (teichmuller (LaurentSeries (ResidueField F)) (laurentResidue (ResidueField F) z)) := by
  rw [laurent_teichmuller]
  change laurentTrunc (ResidueField F) n
    (truncatedDVREquiv F e he h3 n hnpos hn π hπ (Ideal.Quotient.mk _ _)) = _
  rw [truncatedDVREquiv_teichmuller, laurentTrunc_mk]

end
end GL3LLC.CloseFields
