import GL3LLC.StationaryActualQuadraticEvaluation

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryActualPhaseModel

open GL3LLC.LocalCorrectionCharacter GL3LLC.CorrectionCharacter
open GL3LLC.ResidualCharThree GL3LLC.LaurentSupport
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryBaseDenominatorCoordinate GL3LLC.StationaryNormUniformizerChoice
open GL3LLC.StationaryActualQuadraticEvaluation GL3LLC.StationaryQuadraticFormalDepth
open GL3LLC.CubicStationaryArithmetic

set_option maxHeartbeats 4000000 in
/-- For the manuscript's canonical radius and stationary depth, construct
one norm-uniformizer coefficient model and prove the selected quadratic
identity for every compatible formal numerator. The numerical bounds,
finite coefficient expansion, cube root and actual denominator coordinate
are constructed, rather than supplied as certificates. -/
theorem exists_canonical_actual_phase_model
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Module.Free F E] [Algebra.IsSeparable F E]
    [CharP (ResidueField E) 3]
    (hdegree : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w m d : ℕ) (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hjlow : statDepth m w d ≤ d)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsi : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiE : LocalAddCharData E) (hcond : psiE.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
        (((w : ℤ) + 2) : WithTop ℤ))
    (a : ResidueField E) (ha : a ≠ 0)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ∃ (hprec : ((corrR m w + 1 : ℕ) : ℤ) ≤ e)
      (rho : ringOfIntegers F) (p : Polynomial (ResidueField F))
      (C : (ResidueField E)⸨X⸩),
      (rho : F) = Algebra.norm F (pi : E) ∧
      (ValuativeRel.valuation F).IsUniformizer (rho : F) ∧
      p.natDegree < corrR m w + 1 ∧ p.coeff 0 ≠ 0 ∧
      c - (ringPolynomialOfPolynomial F (corrR m w + 1) rho p : F) / (rho : F) ^ d ∈
        lattice F (((corrR m w + 1 : ℕ) : ℤ) - d) ∧
      C ≠ 0 ∧ C.order = -(d : ℤ) ∧
      C ^ 3 = ∑ i : Fin (corrR m w + 1),
        HahnSeries.single (3 * ((i.val : ℤ) - d))
          (extensionResidueMap F E (p.coeff i.val)) ∧
      ∀ Q A D : (ResidueField E)⸨X⸩,
        D ≠ 0 →
        D = shiftedFiniteJet (w : ℤ) (corrR m w)
          (canonicalExtensionJet E e he h3E w (corrR m w) hprec
            (absoluteTraceAddCharThree (ResidueField E) psi0) hPsi psiE hcond pi hpi) →
        D * Q = C * A →
        -((w + d : ℕ) : ℤ) ≤ Q.order →
        (psiE.character
          (-(selectedQFieldAtRadius E w d (statDepth m w d) (corrR m w) pi Q ^ 2 /
            ((2 : E) * ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
              algebraMap F E c)))) : ℂ) =
          (absoluteTraceAddCharThreeUnits (ResidueField E) psi0
            (-logResidue (C ^ 2 * A ^ 2 /
              ((2 : (ResidueField E)⸨X⸩) *
                GL3LLC.FormalResidue.phase (m : ℤ) a C * D))) : ℂ) := by
  have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
  have hram : ramificationIndex F E = 3 := by
    rw [hdegree, hres, mul_one] at hfund
    omega
  obtain ⟨e', delta, he', hdelta, _, hbound, _⟩ :=
    GL3LLC.CubicDifferent.cubic_different_norm_depth F E
      hdegree hres hchar (by norm_num) pi hpi
  have heq : e' = e := WithTop.coe_injective (he'.symm.trans h3F)
  have hdelt : delta = (w : ℤ) + 2 := WithTop.coe_injective (hdelta.symm.trans hderiv)
  have hwE : (w : ℤ) ≤ 3 * e := by rw [heq, hdelt] at hbound; omega
  have hprec := canonical_stationary_coordinate_precision hw hmw hm3w hprime e hwE
  obtain ⟨hRw, hgap, hj, hR⟩ :=
    canonical_stationary_coordinate_bounds hw hmw hm3w hprime hjlow
  obtain ⟨rho, p, C, hnorm, hrho, hp, hp0, hbase, hC0, hCord, hC, _⟩ :=
    exists_norm_denominator_coordinate F E hdegree hres hchar e he h3F h3E
      (corrR m w) m d (S m d) w hprec (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      hRw pi hpi hderiv a c hc
  refine ⟨hprec, rho, p, C, hnorm, hrho, hp, hp0, hbase, hC0, hCord, hC, ?_⟩
  intro Q A D hD hDcoord hDQ hQord
  have hclose : algebraMap F E (rho : F) / (pi : E) ^ 3 - 1 ∈ lattice E (w : ℤ) := by
    rw [hnorm]
    exact norm_uniformizer_relative_error_mem_lattice F E hdegree hres hchar
      (by norm_num) pi hpi (w : ℤ) hderiv
  exact quadratic_phase_at_actual_denominator F E hram hres e he h3E
    w m d (statDepth m w d) (corrR m w) hprime hprec hR hj hRw hgap
    psi0 hPsi psiE hcond pi hpi rho hrho hclose a ha c hc p hbase
    C Q A D hC hD hDcoord hDQ hQord

end GL3LLC.StationaryActualPhaseModel
