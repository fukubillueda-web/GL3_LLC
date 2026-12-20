import GL3LLC.StrictLayerTransfer
import GL3LLC.CubicTraceImage

/-!
# The different of a minimal cubic parameter

For `lem:minimal-cubic-derivative`, the last lattice whose trace contains
one detects the derivative order. In the power basis of a generator β,
the trace of a numerator divided by the derivative is the coefficient
of β². Distinct orders modulo three prevent cancellation of that term.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.MinimalCubicDerivative

variable (F E : Type) [Field F] [Field E] [Algebra F E]
  [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The last vector of the trace-dual basis extracts the quadratic
coefficient of a cubic power-basis expansion. -/
theorem trace_div_derivative (hdeg : Module.finrank F E = 3)
    (β : E) (hgen : Algebra.adjoin F ({β} : Set E) = ⊤) (a : Fin 3 → F) :
    Algebra.trace F E ((∑ i, a i • β ^ i.val) /
      Polynomial.aeval β (Polynomial.derivative (minpoly F β))) = a 2 := by
  have hint : IsIntegral F β := Algebra.IsIntegral.isIntegral β
  let p := PowerBasis.ofAdjoinEqTop hint hgen
  have hp : p.dim = 3 := p.finrank.symm.trans hdeg
  have hdiv : (minpolyDiv F β).natDegree = 2 := by
    rw [natDegree_minpolyDiv, CubicDifferent.minpoly_natDegree_eq_three F E β hgen hdeg]
  have hcoeff : (minpolyDiv F β).coeff 2 = 1 := by
    rw [← hdiv]
    exact (minpolyDiv_monic hint).coeff_natDegree
  have ht (i : Fin 3) : Algebra.trace F E (β ^ i.val /
      Polynomial.aeval β (Polynomial.derivative (minpoly F β))) =
      if i = 2 then 1 else 0 := by
    let j : Fin p.dim := ⟨i.val, by omega⟩
    let k : Fin p.dim := ⟨2, by omega⟩
    have hjk : j = k ↔ i = 2 := by rw [← Fin.val_inj, ← Fin.val_inj]; rfl
    have h := p.basis.trace_mul_traceDual j k
    simp only [Module.Basis.traceDual_powerBasis_eq, p.basis_eq_pow, hjk] at h
    simpa only [p, PowerBasis.ofAdjoinEqTop_gen, j, k, hcoeff, div_eq_mul_inv,
      one_mul] using h
  rw [Finset.sum_div, map_sum]
  simp only [smul_div_assoc, map_smul, ht, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E]

/-- Any trace-one element has order at most that of β²/f'(β),
and the bound is attained. -/
theorem one_mem_trace_iff (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1) (m : ℕ) (hprime : ¬ 3 ∣ m) (β : E)
    (hβ : ord E β = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (d : ℤ) (hd : ord E (Polynomial.aeval β (Polynomial.derivative (minpoly F β))) =
      (d : WithTop ℤ)) (j : ℤ) :
    (1 : F) ∈ Algebra.trace F E '' (lattice E j : Set E) ↔ j + d ≤ -2 * (m : ℤ) := by
  let D := Polynomial.aeval β (Polynomial.derivative (minpoly F β))
  have hD : D ≠ 0 := CubicDifferent.field_minpoly_derivative_ne_zero F E β
  have hgen := CubicMinimalGenerator.adjoin_eq_top F E hdeg hres m hprime β hβ
  have hsq : ord E (β ^ 2) = ((-2 * (m : ℤ) : ℤ) : WithTop ℤ) := by
    rw [ord_pow, hβ, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul]
    push_cast
    ring
  constructor
  · rintro ⟨y, hy, hty⟩
    obtain ⟨a, ha⟩ := StrictLayerTransfer.exists_expansion F E hdeg hres m hprime β hβ (y * D)
    have htop := trace_div_derivative F E hdeg β hgen a
    rw [← ha, mul_div_cancel_right₀ y hD, hty] at htop
    have hprod : (∑ i, a i • β ^ i.val) ∈ lattice E (j + d) := by
      rw [← ha]
      exact mul_mem_lattice E hy ((mem_lattice E).mpr hd.ge)
    have ht := StrictLayerTransfer.terms_mem F E hdeg hres m hprime β hβ a _ hprod 2
    change a 2 • β ^ 2 ∈ lattice E (j + d) at ht
    rwa [← htop, one_smul, mem_lattice, hsq, WithTop.coe_le_coe] at ht
  · intro h
    refine ⟨β ^ 2 / D, ?_,
      StationaryLeadingTrace.trace_pow_two_div_derivative_of_cubic_generator F E β hgen hdeg⟩
    apply (div_mem_lattice_iff E D (β ^ 2) d j hd).mpr
    rw [mem_lattice, hsq, WithTop.coe_le_coe, add_comm]
    exact h

/-- The derivative of the minimal polynomial of a parameter of order
`-m` prime to three has order `w - 2m`, where `w + 2` is the derivative
order at a uniformizer. -/
theorem ord_derivative (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (m : ℕ) (hprime : ¬ 3 ∣ m) (β : E)
    (hβ : ord E β = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
    ord E (Polynomial.aeval β (Polynomial.derivative (minpoly F β))) =
      (((w : ℤ) - 2 * m : ℤ) : WithTop ℤ) := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff E).mpr (CubicDifferent.field_minpoly_derivative_ne_zero F E β))
  have h (j : ℤ) : (j + ((w : ℤ) + 2)) / 3 ≤ 0 ↔ j + d ≤ -2 * (m : ℤ) := by
    have ht := one_mem_trace_iff F E hdeg hres m hprime β hβ d hd.symm j
    rwa [CubicTraceImage.trace_lattice_eq F E hdeg hres pi hpi _ hderiv,
      SetLike.mem_coe, mem_lattice, ord_one, ← WithTop.coe_zero, WithTop.coe_le_coe] at ht
  rw [← hd, WithTop.coe_eq_coe]
  have hlo := h (-(w : ℤ))
  have hhi := h (1 - (w : ℤ))
  omega

end GL3LLC.MinimalCubicDerivative
