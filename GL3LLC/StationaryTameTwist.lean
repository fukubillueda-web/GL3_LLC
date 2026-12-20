import GL3LLC.StationaryNormTwistQuadratic
import GL3LLC.StationaryQuadraticConductor

/-!
# Tame norm twists on the stationary unit layer

The actual cubic norm sends the stationary unit layer into the first
principal-unit layer of the base field. A character trivial on that layer
therefore preserves the original quadratic coefficient and its conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryTameTwist

open GL3LLC.CubicStationaryArithmetic GL3LLC.NonGaloisTraceLattice
open GL3LLC.StationaryCubicNormExpansion GL3LLC.StationaryQuadraticConductor

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

omit [IsTopologicalRing F] [IsModuleTopology F E] in
/-- The cubic norm is a principal unit when the displacement and its
trace have positive depth. The trace depth is derived from the actual
uniformizer derivative. -/
theorem norm_unitFiltration_one_of_trace_depth
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w j : ℕ) (hj : 0 < j) (htraceDepth : 1 ≤ (j + w + 2) / 3)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2 : ℤ) : WithTop ℤ))
    (u : Eˣ) (hu : u ∈ unitFiltration E j) :
    normUnits F E u ∈ unitFiltration F 1 := by
  let x : E := (u : E) - 1
  let A : F := Algebra.trace F E x
  let T : F := Algebra.trace F E (x ^ 2)
  let B : F := (A ^ 2 - T) / 2
  let C : F := Algebra.norm F x
  have hx : x ∈ lattice E (j : ℤ) := unit_displacement_mem E hj hu
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h2])
  have htraceL : ∀ y : E, y ∈ lattice E (j : ℤ) →
      Algebra.trace F E y ∈ lattice F 1 := by
    intro y hy
    have h := trace_mem_lattice_floor_of_separable_stationary
      F E hres pi hpi w ((w : ℤ) + 2) rfl hderiv hy
    rw [hram] at h
    exact lattice_antitone F (by norm_num at h ⊢; omega) h
  have hA : A ∈ lattice F 1 := htraceL x hx
  have hx2 : x ^ 2 ∈ lattice E (j : ℤ) := by
    rw [pow_two]
    exact lattice_antitone E (by omega) (mul_mem_lattice E hx hx)
  have hT : T ∈ lattice F 1 := htraceL (x ^ 2) hx2
  have hA2 : A ^ 2 ∈ lattice F 1 := by
    rw [pow_two]
    exact lattice_antitone F (by norm_num) (mul_mem_lattice F hA hA)
  have hB : B ∈ lattice F 1 := by
    have hnum := sub_mem_lattice F hA2 hT
    have hinv2 : (2 : F)⁻¹ ∈ lattice F 0 := by
      rw [mem_lattice, ord_inv, h2]
      simp
    simpa only [B, div_eq_mul_inv, add_zero] using mul_mem_lattice F hnum hinv2
  have hC : C ∈ lattice F 1 := by
    rw [mem_lattice]
    dsimp [C]
    rw [ord_norm, hres, one_nsmul]
    exact (WithTop.coe_le_coe.mpr (by omega)).trans hx
  have hnorm : (normUnits F E u : F) = 1 + (A + B + C) := by
    change Algebra.norm F (u : E) = _
    rw [show (u : E) = 1 + x by dsimp [x]; ring]
    simpa only [A, B, C, T, add_assoc] using norm_one_add_cubic F E hdeg h2ne x
  apply (mem_unitFiltration_succ_iff_sub_mem_lattice F 0 (normUnits F E u)).2
  rw [hnorm, add_sub_cancel_left]
  exact add_mem_lattice F (add_mem_lattice F hA hB) hC

omit [IsTopologicalRing F] [IsModuleTopology F E] in
/-- The canonical stationary layer for a tame base character maps into
the first principal-unit layer under the actual norm. -/
theorem norm_unitFiltration_stationary_tame
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2 : ℤ) : WithTop ℤ))
    (u : Eˣ) (hu : u ∈ unitFiltration E (statDepth m w 0)) :
    normUnits F E u ∈ unitFiltration F 1 := by
  exact norm_unitFiltration_one_of_trace_depth F E hdeg hram hres hchar
    w (statDepth m w 0) (stationary_basic (d := 0) hm hw hmw hprime).2.1
    (by simpa using stationary_trace_bound (d := 0) hm hw hmw hprime)
    pi hpi hderiv u hu

/-- A tame norm twist preserves the full quadratic coefficient on the
canonical stationary layer and has exact conductor `m-w+1`. -/
theorem tame_twisted_quadratic_and_conductor
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2 : ℤ) : WithTop ℤ))
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (chi : ContinuousQuasiChar E) (nu : ContinuousQuasiChar F) (beta : E)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (hchi : ∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w 0) →
      chi u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F 1 → nu u = 1) :
    (∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w 0) →
      (chi * nu.compNorm : ContinuousQuasiChar E) u =
        psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) ∧
    IsMultiplicativeConductor E (chi * nu.compNorm) (m - w + 1) := by
  have hquad : ∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w 0) →
      (chi * nu.compNorm : ContinuousQuasiChar E) u =
        psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)) := by
    intro u hu
    have hnorm := norm_unitFiltration_stationary_tame F E hdeg hram hres hchar
      m w hm hw hmw hprime pi hpi hderiv u hu
    change chi u * nu (normUnits F E u) = _
    rw [hnu _ hnorm, mul_one, hchi u hu]
  refine ⟨hquad, ?_⟩
  have h2F : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2E : ord E (2 : E) = 0 := by
    simpa only [map_ofNat, h2F, nsmul_zero] using ord_algebraMap F E (2 : F)
  have hjn : statDepth m w 0 ≤ m - w := by
    simp [statDepth, kstar, nstar, S]
  have horder : ord E beta =
      ((-(((m - w + 1 : ℕ) : ℤ) + psiE.conductor)) : WithTop ℤ) := by
    have heq : ((m - w + 1 : ℕ) : ℤ) + psiE.conductor = (m : ℤ) := by
      rw [hcondE]
      omega
    rw [hbeta]
    norm_cast
    omega
  exact conductor_of_quadratic_linearization E (chi * nu.compNorm)
    psiE.character psiE.conductor psiE.isConductor (m - w) (statDepth m w 0)
    (by omega) hjn beta horder h2E hquad

end GL3LLC.StationaryTameTwist
