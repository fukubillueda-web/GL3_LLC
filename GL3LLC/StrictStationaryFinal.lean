import GL3LLC.MixedStrictStationaryQC
import GL3LLC.ManuscriptCorrectionCharacter

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma
open HahnSeries

namespace GL3LLC.StrictStationaryFinal

open GL3LLC.CubicStationaryArithmetic
open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.LaurentSupport
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ResidualCharThree
open GL3LLC.ManuscriptCorrectionCharacter
open GL3LLC.MixedStrictStationaryQC

/-- The strict norm-dual coefficient without a Galois hypothesis. -/
theorem exists_strict_qc_general_separable
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {m w d : Nat}
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hdiff : differentExponent F E = w + 2)
    (psiF : LocalAddCharData F) (hpsiF : psiF.conductor = -1)
    (psiE : LocalAddCharData E)
    (hpsiE : psiE.conductor = (w : ℤ) - 1)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hδord : ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
      ((differentExponent F E : ℤ) : WithTop ℤ)) :
    ∃ q_c : E,
      q_c ∈ lattice E (-((w : ℤ) + d)) ∧
      ∀ x : E, x ∈ lattice E (statDepth m w d : ℤ) →
        psiE.character (q_c * x) =
          psiF.character (c * Algebra.norm F x) := by
  exact exists_strict_qc_separable_of_differentExponent
    F E hw hmw hm3w hprime hj hdeg hres hdiff psiF hpsiF psiE hpsiE
    c hc pi hpi hδord

/-- The actual correction character evaluated on its formal principal unit. -/
theorem actual_kappaBeta_principal_value
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (w m : ℕ) (hhi : m < 3 * w)
    (R : Nat) (a D0 : ResidueField K)
    (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → ResidueField K)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0)
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ))
    (hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ e)
    (z : ResidueField K) :
    letI : CharP (ResidueField K) 3 :=
      residueField_charP_three_of_ord_three_pos K e he h3
    let n := correctionDepth w m
    let H := manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc
    let hn : 0 < n := by
      dsimp [n, correctionDepth]
      omega
    let hHord : H.order = -(n : ℤ) := by
      obtain ⟨hord, _⟩ :=
        manuscriptCorrectionH_order_and_leadingCoeff
          (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
      dsimp [H, n, correctionDepth]
      rw [hord]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    let hH : H ≠ 0 := by
      obtain ⟨_, hlead⟩ :=
        manuscriptCorrectionH_order_and_leadingCoeff
          (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
      intro hzero
      have hc := congrArg HahnSeries.leadingCoeff hzero
      rw [hlead] at hc
      have hmcast : (m : ResidueField K) ≠ 0 := by
        intro hm0
        apply hm
        exact (CharP.intCast_eq_zero_iff (ResidueField K) 3 (m : ℤ)).mp
          (by simpa using hm0)
      have hleadne :
          (m : ResidueField K) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
          (inv_ne_zero (pow_ne_zero 3 hD0))
      exact hleadne (by simpa using hc)
    kappaBeta K e he h3 pi hpi Psi H n hn hprec hH hHord
      ((unitGroupMulEquivRingOfIntegers K).symm
        (localPrincipalRingUnit K pi hpi n hn z) : unitGroup K) =
      Psi (z / (a * D0 ^ 3)) := by
  exact kappaBeta_principal_value K e he h3 pi hpi Psi w m hhi R a D0
    ha hD0 Wc Dc hW0 hDc0 hm hprec z

/-- Field/formal coordinate glue for the strict residue term. -/
theorem field_formal_coordinate_identification
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0) (hAW : A ^ 3 = W)
    (Psi : AddChar k ℂˣ)
    (H : k⸨X⸩) (u : ℂˣ) (fieldPhase : ℂ) (formalPoint : k)
    (hkappa : u = Psi formalPoint)
    (hformal : correctionValue Psi H (phase m a C) =
      Psi (-logResidue
        (C ^ 2 * A ^ 2 / ((2 : k⸨X⸩) * phase m a C * D))))
    (hPsi : Psi = absoluteTraceAddCharThreeUnits k psi0)
    (hcoord : formalPoint =
      -logResidue
        (C ^ 2 * A ^ 2 / ((2 : k⸨X⸩) * phase m a C * D)))
    (hfield : fieldPhase = Psi formalPoint) :
    fieldPhase = u ∧
      u = correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        H (phase m a C) := by
  have huformal :
      u = correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        H (phase m a C) := by
    rw [hkappa, hPsi, hcoord]
    simpa [hPsi] using hformal.symm
  exact ⟨hfield.trans (congrArg (fun z : ℂˣ => (z : ℂ)) hkappa.symm), huformal⟩

/-- The formal endpoint specialized to the actual correction coefficient. -/
theorem actual_formal_stationary_residue_endpoint
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0) (hAW : A ^ 3 = W) :
    correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D) (phase m a C) =
      absoluteTraceAddCharThreeUnits k psi0 (-logResidue
        (C ^ 2 * A ^ 2 / ((2 : k⸨X⸩) * phase m a C * D))) := by
  exact StationaryCorrection.stationaryCorrection_residue_bridge_absoluteTrace
    psi0 m hm a ha A W C D hD hAW

/-! The concrete correction endpoint is already proved above.  This wrapper
uses it to eliminate the redundant abstract `hformal` premise from the
field/formal comparison, without weakening the actual character and
coordinate hypotheses. -/
theorem actual_field_formal_coordinate_identification
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0) (hAW : A ^ 3 = W)
    (Psi : AddChar k ℂˣ)
    (u : ℂˣ) (fieldPhase : ℂ) (formalPoint : k)
    (hkappa : u = Psi formalPoint)
    (hPsi : Psi = absoluteTraceAddCharThreeUnits k psi0)
    (hcoord : formalPoint =
      -logResidue
        (C ^ 2 * A ^ 2 / ((2 : k⸨X⸩) * phase m a C * D)))
    (hfield : fieldPhase = Psi formalPoint) :
    fieldPhase = u ∧
      u = correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D) (phase m a C) := by
  have hformal := actual_formal_stationary_residue_endpoint
    psi0 m hm a ha A W C D hD hAW
  have huformal :
      u = correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D) (phase m a C) := by
    rw [hkappa, hPsi, hcoord]
    simpa using hformal.symm
  exact ⟨hfield.trans (congrArg (fun z : ℂˣ => (z : ℂ)) hkappa.symm), huformal⟩

end GL3LLC.StrictStationaryFinal
