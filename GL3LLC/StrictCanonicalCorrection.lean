import GL3LLC.StrictCubicUniformCorrection
import GL3LLC.CubicDeepCentral

/-!
# The strict correction specified by its two canonical jets

Keep the finite character expansions and norm uniformizer attached to
the continuous quasi-character through the stationary calculation.
Uniqueness lets a parameter adjustment and a comparison use exactly
the same correction.
-/

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StrictCubicKappa

open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ResidualCharThree
open GL3LLC.ManuscriptCorrectionCharacter
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StrictKappaTransportCompatibility
open GL3LLC.CubicStationaryArithmetic
open GL3LLC.StationaryNormUniformizerChoice
open GL3LLC.StationaryCanonicalNormalizedCubic
open GL3LLC.StationaryActualKappaEvaluation
open GL3LLC.StationaryCanonicalCharacterNormalization
open StationaryNormalizedCubicKappa StationaryNormalizedCubicLocalConstant
open StationaryActualBetaOrder

open CubicResidueData ArtinTraceCharacter LocalCorrectionCharacter

variable (F E : Type) [Field F] [Field E] [CharZero F] [CharZero E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  [Algebra.IsSeparable F E]
  [CharP (ResidueField E) 3]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (w m : ℕ) (psi0 : FiniteAddChar (ZMod 3))
  (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
  (pi : ringOfIntegers E)
  (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (a : ResidueField E)

def Canonical (k : ContinuousQuasiChar E) : Prop :=
  let R := corrR m w
  let n := 3*w - m
  let PsiE := absoluteTraceAddCharThree (ResidueField E) psi0
  let psiE := traceAddCharData F E psi
  let r := commonResidue F E hdeg hres
  ∃ (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hPsiE : PsiE ≠ 1) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (rho : ringOfIntegers F) (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (W0 : (ResidueField F)⸨X⸩) (D : (ResidueField E)⸨X⸩),
    (rho : F) = Algebra.norm F (pi : E) ∧
    W0 = finiteJet R (canonicalBaseJetAtRadius
      F e he h3F R hprec (basePsi F psi hpsi) (basePsi_ne_one F psi hpsi)
      psi hpsi rho hrho) ∧
    D = shiftedFiniteJet (w : ℤ) R (canonicalExtensionJet
      E e he h3E w R hprec PsiE hPsiE psiE hcondE pi hpi) ∧
    ∃ (hn : 0 < n) (hkprec : ((n + 1 : ℕ) : ℤ) ≤ 3 * e)
      (hH : actualNegativeCorrectionCoefficient (m : ℤ) a
        (residueLaurentTransport r (dilateLaurentThree W0)) D ≠ 0)
      (hHord : (actualNegativeCorrectionCoefficient (m : ℤ) a
        (residueLaurentTransport r (dilateLaurentThree W0)) D).order = -(n : ℤ)),
      k = continuousKappa E (3 * e) (mul_pos (by norm_num) he) h3E pi hpi
        (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
        (actualNegativeCorrectionCoefficient (m : ℤ) a
          (residueLaurentTransport r (dilateLaurentThree W0)) D)
        n hn hkprec hH hHord

variable {F E hdeg hres w m psi0 psi hpsi pi hpi a}

theorem Canonical.unique {k l : ContinuousQuasiChar E}
    (hk : Canonical F E hdeg hres w m psi0 psi hpsi pi hpi a k)
    (hl : Canonical F E hdeg hres w m psi0 psi hpsi pi hpi a l) : k = l := by
  obtain ⟨e, he, h3, h3', hp, hP, hc, p, hu, W, D, hnorm, rfl, rfl, _, _, _, _, rfl⟩ := hk
  obtain ⟨f, hf, hf3, hf3', hp', hP', hc', q, hv, X, Y, hnorm', rfl, rfl, _, _, _, _, rfl⟩ := hl
  have hef : e = f := WithTop.coe_injective (h3.symm.trans hf3)
  have hpq : p = q := Subtype.ext (hnorm.trans hnorm'.symm)
  subst f q
  rfl

theorem Canonical.trivial {k : ContinuousQuasiChar E}
    (hk : Canonical F E hdeg hres w m psi0 psi hpsi pi hpi a k)
    (j : ℕ) (hj : 3*w - m < j) (u : Eˣ) (hu : u ∈ unitFiltration E j) :
    k u = 1 := by
  obtain ⟨e, he, _, h3, hp, _, _, _, _, W, D, _, _, _, hn, hkprec, hH, hHord, rfl⟩ := hk
  have hu' : u ∈ unitFiltration E (3*w-m+1) := unitFiltration_antitone E hj hu
  let v : unitGroup E := ⟨u, unitFiltration_le_unitGroup E _ hu'⟩
  exact (correctionCharacterOnUnits_of_mem_unitGroup E (3*e) (by omega) h3 pi hpi
      (absoluteTraceAddCharThreeUnits (ResidueField E) psi0) _ _ hn hkprec hH hHord v).trans
    (unitGroupCorrectionCharacter_eq_one_of_mem_unitFiltration E (3*e) (by omega) h3 pi hpi
      _ _ _ hn hkprec hH hHord v hu')

end GL3LLC.StrictCubicKappa
