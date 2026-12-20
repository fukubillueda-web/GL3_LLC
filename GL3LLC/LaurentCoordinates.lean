import GL3LLC.CloseLaurent
import Mathlib.RingTheory.PowerSeries.Evaluation

/-!
# Laurent coordinates for equal-characteristic local fields

The Teichmüller section is additive by Frobenius rigidity. Evaluating
power series at a uniformizer of the complete integer ring is surjective
by successive extraction of residue digits. Localization gives a
bicontinuous isomorphism preserving every integer order.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries

namespace GL3LLC.CloseFields

noncomputable section

/-- Evaluation in the adic topology of a complete ring. -/
private theorem exists_eval {K R : Type} [Field K] [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (f : K →+* R) (p : R) (hp : p ∈ I) :
    ∃ e : K⟦X⟧ →+* R, e PowerSeries.X = p ∧ ∀ c, e (PowerSeries.C c) = f c := by
  letI : WithIdeal R := ⟨I⟩
  letI : WithIdeal K := ⟨⊥⟩
  have ha : IsAdic I := rfl
  obtain ⟨hC, hT⟩ := ha.isAdicComplete_iff.mp (inferInstance : IsAdicComplete I R)
  have hf : Continuous f := (WithIdeal.uniformContinuous_of_map_le (f := f)
    (by change Ideal.map f ⊥ ≤ I; simp)).continuous
  have h : PowerSeries.HasEval p := WithIdeal.isTopologicallyNilpotent_of_mem hp
  refine ⟨PowerSeries.eval₂Hom hf h, ?_, ?_⟩
  · rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
  · intro z
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP F 3]
local notation "k" => ResidueField F
local notation "O" => ringOfIntegers F

/-- The coefficient field section in equal characteristic. -/
def residueSection : k →+* O where
  toFun := teichmuller F
  map_zero' := map_zero _
  map_one' := map_one _
  map_mul' := map_mul _
  map_add' := by
    intro x y
    letI := residueFieldFintype F
    letI : CharP k 3 := CharP.of_ringHom_of_ne_zero (residueMap F) 3 (by decide)
    obtain ⟨n, _, hq⟩ := FiniteField.card k 3
    let a := teichmuller F (x+y)
    let b := teichmuller F x + teichmuller F y
    have he : (a - b) ^ Fintype.card k = a - b := by
      unfold a b
      rw [hq, sub_pow_char_pow, add_pow_char_pow, ← hq, ← map_pow, ← map_pow,
        ← map_pow, FiniteField.pow_card, FiniteField.pow_card, FiniteField.pow_card]
    have hm : (a : F) - b ∈ lattice F 1 :=
      (residueMap_eq_residueMap_iff F a b).mp (by
        simp only [a, b, map_add, residueMap_teichmuller])
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hn
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hn)
    change (d : WithTop ℤ) = ord F ((a : F) - b) at hd
    have hpos : 0 < d := by
      rw [mem_lattice, ← hd, WithTop.coe_le_coe] at hm
      omega
    have he' : ((a : F) - b) ^ Fintype.card k = (a : F) - b :=
      congrArg (fun z : O => (z : F)) he
    have ho := congrArg (ord F) he'
    rw [ord_pow, ← hd, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at ho
    exact (ne_of_gt (lt_mul_of_one_lt_left hpos
      (show (1 : ℤ) < Fintype.card k by exact_mod_cast Fintype.one_lt_card))) ho

@[simp] theorem residueSection_apply (c : k) : residueSection F c = teichmuller F c := rfl

variable (π : F) (hπ : ord F π = 1)

include hπ in
private theorem integer_eval :
    ∃ e : k⟦X⟧ →+* O, (e PowerSeries.X : F) = π ∧
      ∀ c, e (PowerSeries.C c) = teichmuller F c := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  letI := isUniformAddGroup_of_addCommGroup (G := F)
  have h1 : π ∈ lattice F 1 := (mem_lattice F).mpr hπ.ge
  let p : O := ⟨π, (mem_lattice_zero_iff F).mp (lattice_antitone F (by decide) h1)⟩
  obtain ⟨e, he, h⟩ := exists_eval _ (residueSection F) p
    ((mem_lattice_one_iff_mem_maximalIdeal F p).mp h1)
  exact ⟨e, congrArg Subtype.val he, h⟩

omit [CharP F 3] in
private theorem mem_lattice_pi (hπ : ord F π = 1) (i : ℤ) (x : F) :
    x ∈ lattice F i ↔ ∃ u : O, π ^ i * (u : F) = x := by
  rw [lattice_eq_uniformizer_zpow_smul F ((ord_eq_one_iff_isUniformizer F _).mp hπ),
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨⟨y, (mem_lattice_zero_iff F).mp hy⟩, he⟩
  · rintro ⟨u, he⟩
    exact ⟨u, (mem_lattice_zero_iff F).mpr u.property, he⟩

omit [CharP F 3] in
/-- Recursive extraction of digits gives a preimage for every integral element. -/
private theorem eval_surjective (hπ : ord F π = 1) (e : k⟦X⟧ →+* O)
    (hX : (e PowerSeries.X : F) = π)
    (hC : ∀ c, e (PowerSeries.C c) = teichmuller F c) :
    Function.Surjective e := by
  have step : ∀ x : O, ∃ y : O,
      π * (y : F) + (teichmuller F (residueMap F x) : F) = (x : F) := by
    intro x
    have h := (residueMap_eq_residueMap_iff F x (teichmuller F (residueMap F x))).mp
      (residueMap_teichmuller F _).symm
    obtain ⟨y, hy⟩ := (mem_lattice_pi F π hπ _ _).mp h
    rw [zpow_one] at hy
    exact ⟨y, eq_sub_iff_add_eq.mp hy⟩
  choose tail ht using step
  let digits (x : O) := PowerSeries.mk (fun n => residueMap F (tail^[n] x))
  have hd (x : O) : digits x = PowerSeries.X * digits (tail x) +
      PowerSeries.C (residueMap F x) := by
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const (digits x)]
    simp only [digits, PowerSeries.coeff_mk, Function.iterate_succ_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Function.iterate_zero_apply]
  have hprec (n : ℕ) (x : O) : (e (digits x) : F) - x ∈ lattice F n := by
    induction n generalizing x with
    | zero =>
      rw [Nat.cast_zero]
      exact (mem_lattice_zero_iff F).mpr (e (digits x) - x).property
    | succ n ih =>
      have he : (e (digits x) : F) - x =
          π * ((e (digits (tail x)) : F) - (tail x : F)) := by
        rw [hd x, map_add, map_mul, hC, Subring.coe_add, Subring.coe_mul, hX]
        linear_combination ht x
      rw [he, Nat.cast_succ, add_comm]
      exact mul_mem_lattice F ((mem_lattice F).mpr hπ.ge) (ih _)
  intro x
  refine ⟨digits x, Subtype.ext (sub_eq_zero.mp ?_)⟩
  by_contra hn
  obtain ⟨d, hd'⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hn)
  have h := (mem_lattice F).mp (hprec (d.toNat+1) x)
  rw [← hd', WithTop.coe_le_coe] at h
  omega

private theorem exists_coordinates (hπ : ord F π = 1) :
    ∃ E : k⸨X⸩ ≃+* F, E (HahnSeries.single 1 1) = π ∧
      (∀ c : k, E (HahnSeries.C c) = teichmuller F c) ∧
      ∀ i : ℤ, ∀ x, E x ∈ lattice F i ↔ x ∈ lattice k⸨X⸩ i := by
  obtain ⟨e, hX, hC⟩ := integer_eval F π hπ
  have hs := eval_surjective F π hπ e hX hC
  let g := (ringOfIntegers F).subtype.comp e
  have hu : IsUnit (g PowerSeries.X) := by
    change IsUnit (e PowerSeries.X : F)
    rw [hX, isUnit_iff_ne_zero, ← ord_ne_top_iff, hπ]
    simp
  let E : k⸨X⸩ →+* F := IsLocalization.Away.lift PowerSeries.X hu
  have he (f : k⟦X⟧) : E (f : k⸨X⸩) = e f :=
    IsLocalization.Away.lift_eq (S := k⸨X⸩) PowerSeries.X hu f
  let t : k⸨X⸩ := HahnSeries.single 1 1
  have ht : E t = π := by
    rw [show t = (PowerSeries.X : k⟦X⟧) from HahnSeries.ofPowerSeries_X.symm, he, hX]
  have ht' : ord k⸨X⸩ t = 1 := by
    simpa only [laurentUniformizer, laurentIntegers_coe, HahnSeries.ofPowerSeries_X, t]
      using laurentUniformizer_ord k
  have hmem (i : ℤ) (y : F) :
      y ∈ lattice F i ↔ ∃ x : k⸨X⸩, x ∈ lattice k⸨X⸩ i ∧ E x = y := by
    rw [mem_lattice_pi F π hπ]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨f, rfl⟩ := hs u
      refine ⟨t^i * (f : k⸨X⸩), (mem_lattice_pi _ t ht' _ _).mpr
        ⟨laurentIntegers k f, rfl⟩, ?_⟩
      rw [map_mul, map_zpow₀, ht, he]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, rfl⟩ := (mem_lattice_pi _ t ht' i x).mp hx
      obtain ⟨f, rfl⟩ := (laurentIntegers k).surjective u
      exact ⟨e f, by rw [map_mul, map_zpow₀, ht, laurentIntegers_coe, he]⟩
  have surj : Function.Surjective E := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [map_zero, hy]⟩
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hy)
    obtain ⟨x, -, hx⟩ := (hmem i y).mp ((mem_lattice F).mpr hi.le)
    exact ⟨x, hx⟩
  refine ⟨RingEquiv.ofBijective E ⟨E.injective, surj⟩, ht, ?_, ?_⟩
  · intro c
    rw [RingEquiv.ofBijective_apply, ← HahnSeries.ofPowerSeries_C, he, hC]
  · intro i x
    rw [RingEquiv.ofBijective_apply, hmem]
    exact ⟨fun ⟨y,hy,hy'⟩ => E.injective hy' ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- Coordinates attached to the parameter π and the Teichmüller section. -/
def laurentCoordinates : k⸨X⸩ ≃+* F := (exists_coordinates F π hπ).choose

@[simp] theorem laurentCoordinates_X :
    laurentCoordinates F π hπ (HahnSeries.single 1 1) = π :=
  (exists_coordinates F π hπ).choose_spec.1

@[simp] theorem laurentCoordinates_C (c : k) :
    laurentCoordinates F π hπ (HahnSeries.C c) = teichmuller F c :=
  (exists_coordinates F π hπ).choose_spec.2.1 c

theorem laurentCoordinates_single (i : ℤ) (c : k) :
    laurentCoordinates F π hπ (HahnSeries.single i c) = (teichmuller F c : F) * π ^ i := by
  have he : HahnSeries.single i c = HahnSeries.C c * (HahnSeries.single i 1 : k⸨X⸩) := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [he, RatFunc.single_zpow, map_mul, laurentCoordinates_C, map_zpow₀, laurentCoordinates_X]

@[simp] theorem laurentCoordinates_mem_lattice (i : ℤ) (x : k⸨X⸩) :
    laurentCoordinates F π hπ x ∈ lattice F i ↔ x ∈ lattice k⸨X⸩ i :=
  (exists_coordinates F π hπ).choose_spec.2.2 i x

@[simp] theorem laurentCoordinates_ord (x : k⸨X⸩) :
    ord F (laurentCoordinates F π hπ x) = ord k⸨X⸩ x := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := (map_ne_zero_iff _ (laurentCoordinates F π hπ).injective).mpr hx
  obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hn)
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff k⸨X⸩).mpr hx)
  have h := laurentCoordinates_mem_lattice F π hπ
  rw [← hi, ← hj]
  apply le_antisymm
  · exact le_trans ((mem_lattice _).mp ((h i x).mp ((mem_lattice F).mpr hi.le))) hj.ge
  · exact le_trans ((mem_lattice F).mp ((h j x).mpr ((mem_lattice _).mpr hj.le))) hi.ge

private theorem continuous_of_ord {L K : Type} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (e : L ≃+* K)
    (ho : ∀ x : L, ord K (e x) = ord L x) : Continuous e := by
  apply continuous_of_continuousAt_zero e
  rw [ContinuousAt, map_zero]
  intro s hs
  obtain ⟨γ, hγ⟩ := (IsValuativeTopology.mem_nhds_zero_iff s).mp hs
  obtain ⟨y, hy⟩ := ValuativeRel.valuation_surjective (K := K) γ.val
  obtain ⟨z, rfl⟩ := e.surjective y
  have hz : z ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hy
    exact γ.ne_zero hy.symm
  have hv : ValuativeRel.valuation L z ≠ 0 := by
    rw [Ne, ValuativeRel.valuation_eq_zero_iff, ← ord_le_ord_iff, ord_zero, top_le_iff]
    exact (ord_ne_top_iff L).mpr hz
  change e ⁻¹' s ∈ nhds 0
  apply (IsValuativeTopology.mem_nhds_zero_iff _).mpr
  refine ⟨Units.mk0 _ hv, ?_⟩
  intro x hx
  change ValuativeRel.valuation L x < ValuativeRel.valuation L z at hx
  apply hγ
  change ValuativeRel.valuation K (e x) < γ.val
  rw [← hy, ← not_le, ← Valuation.Compatible.vle_iff_le, ← ord_le_ord_iff, ho, ho,
    ord_le_ord_iff, Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation L)]
  exact not_le.mpr hx

theorem continuous_laurentCoordinates : Continuous (laurentCoordinates F π hπ) :=
  continuous_of_ord _ (laurentCoordinates_ord F π hπ)

theorem continuous_laurentCoordinates_symm : Continuous (laurentCoordinates F π hπ).symm :=
  continuous_of_ord _ (fun x => by rw [← laurentCoordinates_ord F π hπ, RingEquiv.apply_symm_apply])

end
end GL3LLC.CloseFields
