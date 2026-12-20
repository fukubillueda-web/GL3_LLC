import GL3LLC.StationaryLeadingTrace
import GL3LLC.ArtinTraceCharacter

/-!
# Exact image of every fractional ideal under the cubic trace

The top trace-dual basis vector has trace one and order 2 - D. Multiplying
it by the requested trace gives a right inverse at every integer lattice
depth. This proves the equality in `lem:cubic-quadratic-constants` and
determines the conductor of the trace character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicTraceImage

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E]

/-- Exact trace image, including all negative depths and the non-Galois case. -/
theorem trace_lattice_eq
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (D : ℤ) (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (D : WithTop ℤ))
    (j : ℤ) :
    Algebra.trace F E '' (lattice E j : Set E) = (lattice F ((j + D) / 3) : Set F) := by
  have hram : ramificationIndex F E = 3 := by
    have h := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdeg, hres, mul_one] at h
    exact h.symm
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    have ht := NonGaloisTraceLattice.trace_mem_lattice_floor_of_separable
      F E hres pi hpi D hderiv hx
    change Algebra.trace F E x ∈ lattice F ((j + D) / 3)
    simpa only [hram, Nat.cast_ofNat] using ht
  · intro hb
    let m := (j + D) / 3
    let y : E := (pi : E) ^ 2 /
      Polynomial.aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E)))
    have hy : y ∈ lattice E (2 - D) := by
      apply (div_mem_lattice_iff E _ ((pi : E) ^ 2) D (2 - D) hderiv).2
      rw [show D + (2 - D) = 2 by omega, mem_lattice, ord_pow, ord_uniformizer E hpi]
      norm_num
    have hbE : algebraMap F E b ∈ lattice E (3 * m) := by
      change b ∈ lattice F m at hb
      rw [mem_lattice] at hb
      rw [mem_lattice, ord_algebraMap, hram]
      have h := nsmul_le_nsmul_right hb 3
      rw [← WithTop.coe_nsmul] at h
      simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h
    refine ⟨algebraMap F E b * y, ?_, ?_⟩
    · exact lattice_antitone E (by dsimp [m]; omega) (mul_mem_lattice E hbE hy)
    · have ht : Algebra.trace F E y = 1 :=
        StationaryLeadingTrace.trace_uniformizer_sq_div_derivative F E hdeg hres pi hpi
      rw [← Algebra.smul_def, map_smul, ht, smul_eq_mul, mul_one]

/-- Conductor under trace in the FML sign convention. -/
theorem conductor_of_trace
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (D : ℤ) (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (D : WithTop ℤ))
    (psiF : LocalAddCharData F) (psiE : LocalAddCharData E)
    (htrace : psiE.character = psiF.character.compTrace) :
    psiE.conductor = 3 * psiF.conductor + D := by
  have hiff (j : ℤ) : -psiE.conductor ≤ j ↔ -psiF.conductor ≤ (j + D) / 3 := by
    rw [← psiE.isConductor.trivialOnLattice_iff, ← psiF.isConductor.trivialOnLattice_iff]
    have ht := trace_lattice_eq F E hdeg hres pi hpi D hderiv j
    constructor
    · intro he b hb
      have hb' : b ∈ Algebra.trace F E '' (lattice E j : Set E) := by rw [ht]; exact hb
      obtain ⟨x, hx, rfl⟩ := hb'
      simpa only [htrace, ContinuousAddChar.compTrace_apply] using he x hx
    · intro hf x hx
      rw [htrace, ContinuousAddChar.compTrace_apply]
      apply hf
      change Algebra.trace F E x ∈ (lattice F ((j + D) / 3) : Set F)
      rw [← ht]
      exact ⟨x, hx, rfl⟩
  have hlow := (hiff (-psiE.conductor)).mp le_rfl
  have hhigh := (hiff (-(3 * psiF.conductor + D))).mpr (by omega)
  omega

/-- The canonical trace pullback has precisely the conductor needed in the
stationary formula when the base character has conductor minus one. -/
theorem traceAddCharData_conductor
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1) :
    (ArtinTraceCharacter.traceAddCharData F E psiF).conductor = (w : ℤ) - 1 := by
  rw [conductor_of_trace F E hdeg hres pi hpi ((w : ℤ) + 2) hderiv psiF _ rfl, hcondF]
  omega

end GL3LLC.CubicTraceImage
