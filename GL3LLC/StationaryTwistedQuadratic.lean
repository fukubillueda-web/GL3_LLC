import GL3LLC.StationaryNormTwistQuadratic
import GL3LLC.StationaryQuadraticConductor
import GL3LLC.StationaryActualDenominatorCompletion

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryTwistedQuadratic

open GL3LLC.CubicStationaryArithmetic
open GL3LLC.StationaryNormTwistQuadratic
open GL3LLC.StationaryQuadraticConductor
open GL3LLC.StationaryActualDenominatorCompletion

/-! The norm twist and its norm-duality correction give the actual
quadratic coefficient. Its order determines the exact conductor. -/

/-- A correction coefficient at depth `-(w+d)` has no quadratic
contribution on a layer with `2*j > d`. -/
theorem correction_quadratic_phase
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E) (w d j : ℕ)
    (hcondE : psiE.conductor = (w : ℤ) - 1)
    (hjd : d < 2 * j) (h2 : ord E (2 : E) = 0)
    (q x : E) (hq : q ∈ lattice E (-((w : ℤ) + d)))
    (hx : x ∈ lattice E (j : ℤ)) :
    psiE.character (q * (x - x ^ 2 / 2)) = psiE.character (q * x) := by
  have hinv2 : (2 : E)⁻¹ ∈ lattice E 0 := by
    rw [mem_lattice, ord_inv, h2]
    simp
  have hx2 : x ^ 2 / 2 ∈ lattice E (2 * (j : ℤ)) := by
    simpa only [pow_two, div_eq_mul_inv, add_zero, two_mul] using
      mul_mem_lattice E (mul_mem_lattice E hx hx) hinv2
  have herr : psiE.character (q * (x ^ 2 / 2)) = 1 := by
    apply psiE.isConductor.trivial
    apply lattice_antitone E (show -psiE.conductor ≤ -((w : ℤ) + d) + 2 * j by
      rw [hcondE]
      omega)
    exact mul_mem_lattice E hq hx2
  have hsum : q * (x - x ^ 2 / 2) + q * (x ^ 2 / 2) = q * x := by ring
  have h := congrArg psiE.character hsum
  rwa [ContinuousAddChar.map_add_eq_mul, herr, mul_one] at h

/-- The norm-duality correction is strictly deeper than the actual
stationary denominator, so it preserves that denominator's order. -/
theorem corrected_coefficient_order
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (m w d : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (hram : ramificationIndex F E = 3)
    (beta : E) (c : F) (q : E)
    (hbeta : ord E beta = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (hc : ord F c = ((-(d : ℤ) : ℤ) : WithTop ℤ))
    (hq : q ∈ lattice E (-((w : ℤ) + d))) :
    ord E (beta + algebraMap F E c + q) = ((-(S m d : ℤ) : ℤ) : WithTop ℤ) := by
  have hb := actualStationaryXnu_order F E m d hprime hram beta c hbeta hc
  change ord E (beta + algebraMap F E c) = _ at hb
  have hd := (stationary_basic (d := d) hm hw hmw hprime).1
  have hdepth : -(S m d : ℤ) < -((w : ℤ) + d) := by
    unfold nstar at hd
    omega
  have hlt : ord E (beta + algebraMap F E c) < ord E q := by
    rw [hb]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hdepth) hq
  rw [ord_add_eq_min E (ne_of_lt hlt), min_eq_left (le_of_lt hlt), hb]
  simp

section Cubic

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

/-- Multiplying the original quadratic character by the actual norm twist
gives the quadratic phase with its norm-duality correction. -/
theorem twisted_quadratic_on_stationary_units
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w d : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2 : ℤ) : WithTop ℤ))
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (chi : ContinuousQuasiChar E) (nu : ContinuousQuasiChar F)
    (beta : E) (c : F) (q : E)
    (hc : ord F c = ((-(d : ℤ) : ℤ) : WithTop ℤ))
    (hchi : ∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w d) →
      chi u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu u = psiF.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (hq : q ∈ lattice E (-((w : ℤ) + d)))
    (hdual : ∀ x : E, x ∈ lattice E (statDepth m w d : ℤ) →
      psiE.character (q * x) = psiF.character (c * Algebra.norm F x)) :
    ∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w d) →
      (chi * nu.compNorm : ContinuousQuasiChar E) u = psiE.character
        ((beta + algebraMap F E c + q) * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)) := by
  have h2F : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2E : ord E (2 : E) = 0 := by
    simpa only [map_ofNat, h2F, nsmul_zero] using ord_algebraMap F E (2 : F)
  have hb := stationary_basic (d := d) hm hw hmw hprime
  intro u hu
  have hx := unit_displacement_mem E hb.2.1 hu
  have hnorm := norm_twist_quadratic_on_stationary_units F E hdeg hram hres hchar
    m w d hm hw hmw hprime pi hpi hderiv psiF hcondF psiE htrace nu c hc hnu u hu
  have hqphase := correction_quadratic_phase E psiE w d (statDepth m w d)
    hcondE hb.2.2.2 h2E q ((u : E) - 1) hq hx
  change chi u * nu (normUnits F E u) = _
  rw [hchi u hu, hnorm, ← hdual _ hx, ← hqphase,
    ← ContinuousAddChar.map_add_eq_mul, ← ContinuousAddChar.map_add_eq_mul]
  congr 1
  ring

/-- The actual twisted character has the stated quadratic coefficient and
exact conductor. Neither its phase nor its conductor is an input. -/
theorem twisted_quadratic_order_and_conductor
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w d : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2 : ℤ) : WithTop ℤ))
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (chi : ContinuousQuasiChar E) (nu : ContinuousQuasiChar F)
    (beta : E) (c : F) (q : E)
    (hbeta : ord E beta = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (hc : ord F c = ((-(d : ℤ) : ℤ) : WithTop ℤ))
    (hchi : ∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w d) →
      chi u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu u = psiF.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (hq : q ∈ lattice E (-((w : ℤ) + d)))
    (hdual : ∀ x : E, x ∈ lattice E (statDepth m w d : ℤ) →
      psiE.character (q * x) = psiF.character (c * Algebra.norm F x)) :
    (∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w d) →
      (chi * nu.compNorm : ContinuousQuasiChar E) u = psiE.character
        ((beta + algebraMap F E c + q) * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) ∧
    ord E (beta + algebraMap F E c + q) = ((-(S m d : ℤ) : ℤ) : WithTop ℤ) ∧
    IsMultiplicativeConductor E (chi * nu.compNorm) (nstar m w d + 1) := by
  have hquad := twisted_quadratic_on_stationary_units F E hdeg hram hres hchar
    m w d hm hw hmw hprime pi hpi hderiv psiF hcondF psiE hcondE htrace
    chi nu beta c q hc hchi hnu hq hdual
  have horder := corrected_coefficient_order F E m w d hm hw hmw hprime hram
    beta c q hbeta hc hq
  refine ⟨hquad, horder, ?_⟩
  have h2F : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2E : ord E (2 : E) = 0 := by
    simpa only [map_ofNat, h2F, nsmul_zero] using ord_algebraMap F E (2 : F)
  have hb := stationary_basic (d := d) hm hw hmw hprime
  have hn : 0 < nstar m w d := by omega
  have hjn : statDepth m w d ≤ nstar m w d := by
    unfold statDepth kstar
    omega
  have horder' : ord E (beta + algebraMap F E c + q) =
      ((-(((nstar m w d + 1 : ℕ) : ℤ) + psiE.conductor) : ℤ) : WithTop ℤ) := by
    rw [horder, hcondE]
    congr 1
    have hwm : w ≤ S m d := by unfold S; omega
    unfold nstar
    omega
  exact conductor_of_quadratic_linearization E (chi * nu.compNorm)
    psiE.character psiE.conductor psiE.isConductor (nstar m w d) (statDepth m w d)
    hn hjn (beta + algebraMap F E c + q) horder' h2E hquad

end Cubic
end GL3LLC.StationaryTwistedQuadratic
