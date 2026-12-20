import GL3LLC.CubicResidueData
import Mathlib.RingTheory.Henselian

/-!
# Uniformizer normalization for a strict cubic parameter

If the leading coefficient agrees with the prescribed Teichmüller lift
to positive depth, a principal unit corrects the uniformizer. The geometric
sum of powers of the Hensel lift reduces to `m`, so the correction retains
the entire initial precision.
-/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.StrictBetaNormalization

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

private theorem order_of_nonzero_residue (x : ringOfIntegers E) (hx : residueMap E x ≠ 0) :
    ord E (x : E) = 0 := by
  have h₀ := (mem_lattice_zero_iff E).mpr x.property
  rw [Ne, residueMap_eq_zero_iff, mem_lattice] at hx
  rw [mem_lattice] at h₀
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((lt_of_not_ge hx).trans_le le_top).ne
  rw [← hn] at hx h₀ ⊢
  rw [WithTop.coe_le_coe] at h₀ hx
  exact_mod_cast (show n = 0 by omega)

variable (hchar : residueCharacteristic E = 3) (m : ℕ) (hp : ¬ 3 ∣ m)

include hchar hp

/-- The principal `m`-th root of a unit congruent to one modulo depth `l`
is itself congruent to one modulo depth `l`. -/
theorem principal_root (t : ringOfIntegers E) (l : ℤ) (hl : 1 ≤ l)
    (ht : (t : E) - 1 ∈ lattice E l) :
    ∃ r : ringOfIntegers E, (r : E) ^ m = (t : E) ∧
      (r : E) - 1 ∈ lattice E l ∧ ord E (r : E) = 0 := by
  haveI : HenselianRing (ringOfIntegers E) (IsLocalRing.maximalIdeal (ringOfIntegers E)) := by
    letI := IsTopologicalAddGroup.rightUniformSpace E
    letI := isUniformAddGroup_of_addCommGroup (G := E)
    infer_instance
  have hm : m ≠ 0 := fun he => hp (he.symm ▸ dvd_zero 3)
  have hmres : (m : ResidueField E) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ResidueField E) (ringChar (ResidueField E))]
    change ¬ residueCharacteristic E ∣ m
    rwa [hchar]
  let f : (ringOfIntegers E)[X] := X ^ m - C t
  have hval : f.eval 1 ∈ IsLocalRing.maximalIdeal (ringOfIntegers E) := by
    apply (mem_lattice_one_iff_mem_maximalIdeal E _).mp
    simpa [f] using neg_mem_lattice E (lattice_antitone E hl ht)
  have hderiv : IsUnit (residueMap E (f.derivative.eval 1)) := by
    rw [isUnit_iff_ne_zero]
    simpa [f, derivative_X_pow] using hmres
  obtain ⟨r, hr, hr1⟩ := HenselianRing.is_henselian f (monic_X_pow_sub_C t hm) 1 hval hderiv
  have hrpow : r ^ m = t := by simpa [IsRoot.def, f, sub_eq_zero] using hr
  have hrres : residueMap E r = 1 := by
    have he := (residueMap_eq_zero_iff E _).mpr ((mem_lattice_one_iff_mem_maximalIdeal E _).mpr hr1)
    rwa [map_sub, map_one, sub_eq_zero] at he
  let s : ringOfIntegers E := ∑ i ∈ Finset.range m, r ^ i
  have hs : ord E (s : E) = 0 := by
    apply order_of_nonzero_residue
    simpa [s, map_sum, hrres] using hmres
  have hprod : s * (r - 1) = t - 1 := by rw [← hrpow]; exact geom_sum_mul r m
  have hmem : (s : E) * ((r : E) - 1) ∈ lattice E l := by
    change ((s * (r - 1) : ringOfIntegers E) : E) ∈ lattice E l
    rw [hprod]
    exact ht
  refine ⟨r, by exact_mod_cast hrpow, ?_, order_of_nonzero_residue E r (by simp [hrres])⟩
  rwa [mem_lattice, ord_mul, hs, zero_add, ← mem_lattice] at hmem

variable (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (a : ResidueField E) (ha : a ≠ 0)

include hβ hpi ha

/-- Correct a uniformizer without losing any of the given relative precision. -/
theorem normalize_at_depth (l : ℤ) (hl : 1 ≤ l)
    (haeq : β * (pi : E)^m - (teichmuller E a : E) ∈ lattice E l) :
    ∃ q : ringOfIntegers E, (ValuativeRel.valuation E).IsUniformizer (q : E) ∧
      (q : E) - (pi : E) ∈ lattice E (l + 1) ∧
      β = (teichmuller E a : E) * (q : E)^(-(m : ℤ)) := by
  let b := β * (pi : E) ^ m
  have hb : ord E b = 0 := by
    dsimp [b]
    rw [ord_mul, hβ, ord_pow, ord_uniformizer E hpi]
    simp
  have hbne : b ≠ 0 := (ord_ne_top_iff E).mp (by simp [hb])
  have haord : ord E (teichmuller E a : E) = 0 :=
    order_of_nonzero_residue E _ (by rwa [residueMap_teichmuller])
  let t : ringOfIntegers E := ⟨(teichmuller E a : E) / b,
    (mem_lattice_zero_iff E).mp (by rw [mem_lattice, ord_div, haord, hb]; simp)⟩
  have ht : (t : E) - 1 ∈ lattice E l := by
    change (teichmuller E a : E) / b - 1 ∈ lattice E l
    rw [div_sub_one hbne, div_mem_lattice_iff E b _ 0 l hb, zero_add, ← neg_sub]
    exact neg_mem_lattice E haeq
  obtain ⟨r, hr, hr1, hrord⟩ := principal_root E hchar m hp t l hl ht
  have hq : (ValuativeRel.valuation E).IsUniformizer ((r : E) * (pi : E)) := by
    rw [← ord_eq_one_iff_isUniformizer, ord_mul, hrord, zero_add]
    exact ord_uniformizer E hpi
  refine ⟨r * pi, hq, ?_, ?_⟩
  · change (r : E) * (pi : E) - (pi : E) ∈ lattice E (l + 1)
    rw [← sub_one_mul]
    exact mul_mem_lattice E hr1 ((mem_lattice E).mpr (ord_uniformizer E hpi).ge)
  · change β = (teichmuller E a : E) * ((r : E) * (pi : E)) ^ (-(m : ℤ))
    rw [zpow_neg, zpow_natCast, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hq.ne_zero),
      mul_pow, hr, mul_left_comm]
    exact div_mul_cancel₀ _ hbne

/-- A prescribed nonzero leading residue determines a normalized
uniformizer congruent to the initial one modulo the square of the maximal ideal. -/
theorem normalize (haeq : β * (pi : E)^m - (teichmuller E a : E) ∈ lattice E 1) :
    ∃ q : ringOfIntegers E, (ValuativeRel.valuation E).IsUniformizer (q : E) ∧
      (q : E) - (pi : E) ∈ lattice E 2 ∧
      β = (teichmuller E a : E) * (q : E)^(-(m : ℤ)) :=
  normalize_at_depth E hchar m hp β hβ pi hpi a ha 1 le_rfl haeq

end GL3LLC.StrictBetaNormalization
