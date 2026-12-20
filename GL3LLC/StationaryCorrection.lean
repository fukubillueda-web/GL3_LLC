import GL3LLC.CorrectionCharacter
import GL3LLC.ResidualCharThree

open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries

namespace GL3LLC.StationaryCorrection

open LanglandsFirstMainLemma
open GL3LLC.LaurentSupport
open GL3LLC.FormalResidue
open GL3LLC.CorrectionCharacter
open GL3LLC.ResidualCharThree

/-- The formal stationary correction for the actual absolute-trace residue
character.  Unlike the generic bridge, no Frobenius-invariance hypothesis
remains: it is proved from invariance of the finite-field absolute trace. -/
theorem stationaryCorrection_residue_bridge_absoluteTrace
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) :
    correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D)
        (phase m a C) =
      absoluteTraceAddCharThreeUnits k psi0 (-
        logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : k⸨X⸩) * phase m a C * D))) := by
  exact stationaryCorrection_residue_bridge
    (absoluteTraceAddCharThreeUnits k psi0)
    (absoluteTraceAddCharThreeUnits_cube k psi0)
    m hm a ha A W C D hD hAW

/-- Manuscript branch (3d<m), with the actual absolute-trace character. -/
theorem stationaryCorrection_monomial_unit_absoluteTrace
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) :
    correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D)
        (1 + C ^ 3 / monomial m a) =
      absoluteTraceAddCharThreeUnits k psi0 (-
        logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : k⸨X⸩) * phase m a C * D))) := by
  exact stationaryCorrection_monomial_unit
    (absoluteTraceAddCharThreeUnits k psi0)
    (absoluteTraceAddCharThreeUnits_cube k psi0)
    m hm a ha A W C D hD hAW

/-- Manuscript branch (3d>m), with the actual absolute-trace character. -/
theorem stationaryCorrection_cube_unit_absoluteTrace
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) (hC : C ≠ 0) :
    correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D)
        (1 + monomial m a / C ^ 3) =
      absoluteTraceAddCharThreeUnits k psi0 (-
        logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : k⸨X⸩) * phase m a C * D))) := by
  exact stationaryCorrection_cube_unit
    (absoluteTraceAddCharThreeUnits k psi0)
    (absoluteTraceAddCharThreeUnits_cube k psi0)
    m hm a ha A W C D hD hAW hC

end GL3LLC.StationaryCorrection
