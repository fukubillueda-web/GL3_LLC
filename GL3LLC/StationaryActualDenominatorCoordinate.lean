import GL3LLC.StationaryScaledDenominatorPolynomial
import GL3LLC.StationaryNormUniformizerPowers
import GL3LLC.StationaryPrescribedDenominatorTransport

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryActualDenominatorCoordinate

open GL3LLC.LocalCorrectionCharacter GL3LLC.TruncatedCorrection
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryScaledDenominatorPolynomial
open GL3LLC.StationaryNormUniformizerPowers

noncomputable section

set_option maxHeartbeats 2000000

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- The finite norm-uniformizer expansion, with its negative powers retained. -/
def finiteLaurentValue {N : ℕ} (d : ℕ) (rho : E)
    (b : Fin N → ResidueField E) : E :=
  ∑ i : Fin N, (teichmuller E (b i) : E) * rho ^ ((i.val : ℤ) - d)

/-- An integral model for the scaled denominator, obtained by replacing
the norm uniformizer with the cube of the extension uniformizer. -/
def scaledDenominatorRingModel (m d S N : ℕ)
    (pi : ringOfIntegers E) (a : ResidueField E)
    (b : Fin N → ResidueField E) : ringOfIntegers E :=
  2 * (teichmuller E a * pi ^ (S - m) +
    ∑ i : Fin N, teichmuller E (b i) * pi ^ (S - 3 * d + 3 * i.val))

theorem scaled_pure_denominator_identity
    (m d S N : ℕ) (hm : m ≤ S) (hd : 3 * d ≤ S)
    (pi : ringOfIntegers E) (hpi : (pi : E) ≠ 0)
    (a : ResidueField E) (b : Fin N → ResidueField E) :
    ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
      ∑ i : Fin N, (teichmuller E (b i) : E) *
        (pi : E) ^ (3 * ((i.val : ℤ) - d))) *
        ((2 : E) * (pi : E) ^ S) =
      (scaledDenominatorRingModel E m d S N pi a b : E) := by
  have hb : (pi : E) ^ (-(m : ℤ)) * (pi : E) ^ S =
      (pi : E) ^ (S - m) := by
    rw [← zpow_natCast, ← zpow_add₀ hpi]
    have h : -(m : ℤ) + (S : ℤ) = ((S - m : ℕ) : ℤ) := by omega
    rw [h, zpow_natCast]
  have hc (i : Fin N) :
      (pi : E) ^ (3 * ((i.val : ℤ) - d)) * (pi : E) ^ S =
        (pi : E) ^ (S - 3 * d + 3 * i.val) := by
    rw [← zpow_natCast, ← zpow_add₀ hpi]
    have h : 3 * ((i.val : ℤ) - d) + (S : ℤ) =
        ((S - 3 * d + 3 * i.val : ℕ) : ℤ) := by omega
    rw [h, zpow_natCast]
  have hsum : (∑ i : Fin N, (teichmuller E (b i) : E) *
      (pi : E) ^ (3 * ((i.val : ℤ) - d))) * (pi : E) ^ S =
      ∑ i : Fin N, (teichmuller E (b i) : E) *
        (pi : E) ^ (S - 3 * d + 3 * i.val) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, hc]
  have htwoCast : ((2 : ringOfIntegers E) : E) = (2 : E) := rfl
  dsimp [scaledDenominatorRingModel]
  push_cast
  calc
    _ = 2 * ((teichmuller E a : E) *
        ((pi : E) ^ (-(m : ℤ)) * (pi : E) ^ S) +
          (∑ i : Fin N, (teichmuller E (b i) : E) *
            (pi : E) ^ (3 * ((i.val : ℤ) - d))) * (pi : E) ^ S) := by ring
    _ = _ := by rw [hb, hsum, htwoCast]

variable [CharZero E]

theorem scaledDenominatorRingModel_coordinate
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R m d S N : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hm : m ≤ S) (hd : 3 * d ≤ S)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (a : ResidueField E) (b : Fin N → ResidueField E)
    (C : (ResidueField E)⸨X⸩)
    (hC : C ^ 3 = ∑ i : Fin N,
      HahnSeries.single (3 * ((i.val : ℤ) - d)) (b i)) :
    truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
        (by omega) (by omega) pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1))
          (scaledDenominatorRingModel E m d S N pi a b)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) (R + 1))
        (PowerSeries.C (2 : ResidueField E) *
          scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase m a C)) := by
  rw [scaledLaurentPowerSeries_phase_of_cube_eq m d S N hm hd a b C hC]
  simp only [scaledDenominatorRingModel, map_mul, map_add, map_sum, map_pow,
    map_ofNat, truncatedDVREquiv_teichmuller, truncatedDVREquiv_uniformizer]

/-- The actual scaled denominator has the stated coordinate. The hypothesis
on `c` is a finite expansion remainder, supplied from the base field by the
separate expansion theorem; no denominator or quadratic coordinate is assumed. -/
theorem exists_actual_scaled_denominator_coordinate
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R m d S N w : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hm : m ≤ S) (hd : 3 * d ≤ S) (hRw : R < w)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (rho : E) (hrho : rho / (pi : E) ^ 3 - 1 ∈ lattice E (w : ℤ))
    (a : ResidueField E) (b : Fin N → ResidueField E) (c : E)
    (hrem : c - finiteLaurentValue E d rho b ∈
      lattice E ((R : ℤ) + 1 - S))
    (C : (ResidueField E)⸨X⸩)
    (hC : C ^ 3 = ∑ i : Fin N,
      HahnSeries.single (3 * ((i.val : ℤ) - d)) (b i)) :
    ∃ z : ringOfIntegers E,
      (z : E) = ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) + c) *
        ((2 : E) * (pi : E) ^ S) ∧
      truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
          (by omega) (by omega) pi hpi
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1)) z) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField E) (R + 1))
          (PowerSeries.C (2 : ResidueField E) *
            scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase m a C)) := by
  let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
  let v : E := ∑ i : Fin N, (teichmuller E (b i) : E) *
    (pi : E) ^ (3 * ((i.val : ℤ) - d))
  let z0 : ringOfIntegers E := scaledDenominatorRingModel E m d S N pi a b
  have hp : (pi : E) ^ S ∈ lattice E (S : ℤ) := by
    rw [mem_lattice, ord_pow, ord_uniformizer E hpi]
    simp
  have hscaled : (c - finiteLaurentValue E d rho b) * (pi : E) ^ S ∈
      lattice E ((R : ℤ) + 1) := by
    simpa using mul_mem_lattice E hrem hp
  have hreplace := finite_laurent_norm_replacement_fintype_scaled E
    rho (pi : E) (w : ℤ) (d : ℤ) (S : ℤ) (by omega)
    (ord_uniformizer E hpi) hrho
    (fun i : Fin N => teichmuller E (b i))
    (fun i : Fin N => (i.val : ℤ) - d) (by intro i; omega)
  have hreplace' : finiteLaurentValue E d rho b * (pi : E) ^ S - v * (pi : E) ^ S ∈
      lattice E ((R : ℤ) + 1) := by
    apply lattice_antitone E (by omega : (R : ℤ) + 1 ≤ (S : ℤ) - 3 * d + w)
    simpa [finiteLaurentValue, v] using hreplace
  have hdiff : (c - v) * (pi : E) ^ S ∈ lattice E ((R : ℤ) + 1) := by
    have hh := add_mem_lattice E hscaled hreplace'
    convert hh using 1
    ring
  have htwo : (2 : E) ∈ lattice E 0 := by
    apply (mem_lattice_zero_iff E).2
    simpa using (ringOfIntegers E).add_mem
      (ringOfIntegers E).one_mem (ringOfIntegers E).one_mem
  have hdiff2 := mul_mem_lattice E htwo hdiff
  have hmodel : (beta + v) * ((2 : E) * (pi : E) ^ S) = (z0 : E) :=
    scaled_pure_denominator_identity E m d S N hm hd pi hpi.ne_zero a b
  have hzerr : (beta + c) * ((2 : E) * (pi : E) ^ S) - (z0 : E) ∈
      lattice E ((R : ℤ) + 1) := by
    rw [← hmodel]
    convert hdiff2 using 1 <;> ring
  have hzint : (beta + c) * ((2 : E) * (pi : E) ^ S) ∈ ringOfIntegers E := by
    apply (mem_lattice_zero_iff E).1
    have hh := add_mem_lattice E
      (lattice_antitone E (by omega : (0 : ℤ) ≤ (R : ℤ) + 1) hzerr)
      ((mem_lattice_zero_iff E).2 z0.property)
    convert hh using 1
    ring
  let z : ringOfIntegers E := ⟨(beta + c) * ((2 : E) * (pi : E) ^ S), hzint⟩
  refine ⟨z, rfl, ?_⟩
  have hmem : z - z0 ∈ IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1) := by
    apply (mem_maximalIdeal_pow_iff_mem_lattice E (R + 1) (z - z0)).2
    change (z : E) - (z0 : E) ∈ lattice E ((R + 1 : ℕ) : ℤ)
    simpa only [Nat.cast_add, Nat.cast_one] using hzerr
  have hquot := (Ideal.Quotient.mk_eq_mk_iff_sub_mem z z0).2 hmem
  rw [hquot]
  exact scaledDenominatorRingModel_coordinate E e he h3 R m d S N hprec
    hm hd pi hpi a b C hC

end

end GL3LLC.StationaryActualDenominatorCoordinate
