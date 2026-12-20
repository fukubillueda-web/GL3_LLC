import GL3LLC.StationaryCubicRootAssembly
import GL3LLC.CorrectionFieldJetsCanonical
import GL3LLC.StationaryEpsilonAssembly
import GL3LLC.StationaryQuadraticPhaseBridge

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma
open HahnSeries

namespace GL3LLC.StationaryFieldFormalBridge

open GL3LLC.CorrectionCharacter
open GL3LLC.CorrectionFieldJets
open GL3LLC.FormalResidue
open GL3LLC.LaurentSupport
open GL3LLC.ResidualCharThree
open GL3LLC.StrictStationaryCoordinates
open GL3LLC.StrictStationaryFinal
open GL3LLC.StrictStationaryLaurentCoordinates
open GL3LLC.StationaryCubicRootAssembly
open GL3LLC.StationaryCorrection
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.StationaryQuadraticPhaseBridge

/-!
This file isolates the part of the normalized-cubic stationary argument that
is genuinely available from the current local-field and finite-coordinate
interfaces.  In particular, the field/formal value is never inserted as a
premise here.  The last comment below records the one missing map from the
finite-DVR quotient to the formal Laurent residue.
-/

/- The canonical residue character commutes with the totally ramified cubic
   residue equivalence.  This is the absolute-trace compatibility needed to
   transport the formal residue value to the extension residue field. -/
theorem absolute_trace_residue_compatibility
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharF : CharP (ResidueField F) 3)
    (hcharE : CharP (ResidueField E) 3)
    (psi0 : FiniteAddChar (ZMod 3)) (z : ResidueField F) :
    absoluteTraceAddCharThreeUnits (ResidueField E) psi0
        ((residueFieldEquiv_of_cubic_totally_ramified F E hdegree
          (by
            have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
            rw [hdegree, hres, mul_one] at hfund
            omega)) z) =
      absoluteTraceAddCharThreeUnits (ResidueField F) psi0 z := by
  exact canonicalResidueCharacterCompatibility_of_cubic_totally_ramified
    F E hdegree hres hcharF hcharE psi0 z

/-- The manuscript norm-duality equation gives the trace-character certificate.
Only character values are equated: a linear trace is not equated with the
cubic norm as a field element. -/
theorem trace_character_certificate_of_norm_dual
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    (psiF : LocalAddCharData F) (psiE : LocalAddCharData E)
    (htrace : psiE.character = psiF.character.compTrace)
    (q_c : E) (c : F) (X : Set E)
    (hdual : ∀ x ∈ X, psiE.character (q_c * x) =
      psiF.character (c * Algebra.norm F x)) :
    ∀ x ∈ X, psiF.character (Algebra.trace F E (q_c * x)) =
      psiF.character (c * Algebra.norm F x) := by
  intro x hx
  simpa only [htrace, ContinuousAddChar.compTrace_apply] using hdual x hx

/- The field character evaluation is a consequence of trace compatibility;
   no correction value or formal point occurs in this theorem. The
   certificate is equality of character values, as in eq:strict-norm-dual,
   rather than an exact trace/norm identity in the base field. -/
theorem qc_character_evaluation_of_trace_certificate
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    [IsTopologicalRing F]
    [IsModuleTopology F E]
    (psiF : LocalAddCharData F) (psiE : LocalAddCharData E)
    (htrace : psiE.character = psiF.character.compTrace)
    (q_c : E) (c : F) (X : Set E)
    (hcertificate : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x)) :
    ∀ x ∈ X,
      psiE.character (q_c * x) =
        psiF.character (c * Algebra.norm F x) := by
  intro x hx
  rw [htrace, ContinuousAddChar.compTrace_apply]
  exact hcertificate x hx

/- Both coefficient representatives have the same trace-character
   certificate.  Finite-duality injectivity then identifies their quotient
   classes; equality of field elements is neither assumed nor concluded. -/
theorem selected_qc_class_of_trace_certificates
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    [IsTopologicalRing F]
    [IsModuleTopology F E]
    (psiF : LocalAddCharData F) (psiE : LocalAddCharData E)
    (htrace : psiE.character = psiF.character.compTrace)
    (w d j : ℤ) (hcond : psiE.conductor = w - 1)
    (hjd : j ≤ d + 1) (q_c Q : E) (c : F) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E j → x ∈ X)
    (hcertificate_c : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hcertificate_Q : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (Q * x)) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈ lattice E ((1 - w) - (d + 1)))
    (hQ_mem : Q ∈ lattice E ((1 - w) - (d + 1))) :
    latticeQuotientMk E (sub_le_sub_left hjd (1 - w))
        ⟨q_c, hqc_mem⟩ =
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w))
        ⟨Q, hQ_mem⟩ := by
  have hqc_eval := qc_character_evaluation_of_trace_certificate
    F E psiF psiE htrace q_c c X hcertificate_c
  have hQ_eval := qc_character_evaluation_of_trace_certificate
    F E psiF psiE htrace Q c X hcertificate_Q
  refine qc_to_Q_finite_duality_class E psiE w d j hcond hjd q_c Q ?_ hqc_mem hQ_mem
  intro x hx
  exact (hqc_eval x (hX x hx)).trans (hQ_eval x (hX x hx)).symm

/- The finite-duality class equality is already enough to replace the selected
   q_c representative by the normalized coordinate Q inside the quadratic
   stationary phase.  No field/formal evaluation map is used here. -/
theorem trace_certificates_imply_negative_quadratic_phase
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    [IsTopologicalRing F]
    [IsModuleTopology F E]
    (psiF : LocalAddCharData F) (psiE : LocalAddCharData E)
    (htrace : psiE.character = psiF.character.compTrace)
    (w d S j : ℤ) (hcond : psiE.conductor = w - 1)
    (hjd : j ≤ d + 1) (q_c Q xnu : E) (c : F) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E j → x ∈ X)
    (hcertificate_c : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hcertificate_Q : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (Q * x)) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈ lattice E ((1 - w) - (d + 1)))
    (hQ_mem : Q ∈ lattice E ((1 - w) - (d + 1)))
    (hxnu : ord E xnu = ((-S : ℤ) : WithTop ℤ))
    (h2 : ord E (2 : E) = (0 : WithTop ℤ))
    (hj : j ≤ S - w - d) :
    psiE.character (-(Q ^ 2 / ((2 : E) * xnu))) =
      psiE.character (-(q_c ^ 2 / ((2 : E) * xnu))) := by
  have hclass := selected_qc_class_of_trace_certificates
    F E psiF psiE htrace w d j hcond hjd q_c Q c X hX
      hcertificate_c hcertificate_Q hqc_mem hQ_mem
  exact quotient_class_eq_implies_negative_quadratic_phase
      E psiE w d S j hcond hjd q_c Q xnu
      hqc_mem hQ_mem hclass hxnu h2 hj

/- The approved norm replacement and truncated-DVR transport used by the
   manuscript are already available as
   `truncatedDVR_finiteLaurent_coordinate_map_at_correction_depth`.  It is
   intentionally used at the application site rather than restated here:
   restating its large quotient expression causes elaboration timeouts without
   adding a new bridge theorem.
-/

/- The normalized formal coordinate is unique once the two dilated cube
   equations are fixed. -/
theorem normalized_coordinate_is_unique
    {k : Type*} [Field k] [CharP k 3]
    {A A' C C' W c D : k⸨X⸩}
    (hA : A ^ 3 = W) (hA' : A' ^ 3 = W)
    (hC : C ^ 3 = c) (hC' : C' ^ 3 = c) :
    normalizedCubicCoordinate A C D =
      normalizedCubicCoordinate A' C' D := by
  exact normalized_coordinate_unique_of_dilated_cubes hA hA' hC hC'

/- The formal endpoint is fully closed, including the absolute-trace
   identification of the correction value. -/
theorem formal_absolute_trace_correction_value
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0) (hAW : A ^ 3 = W) :
    correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D) (phase m a C) =
      absoluteTraceAddCharThreeUnits k psi0
        (-logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : k⸨X⸩) * phase m a C * D))) := by
  exact stationaryCorrection_residue_bridge_absoluteTrace
    psi0 m hm a ha A W C D hD hAW

/-!
Smallest remaining manuscript input.

The preceding theorems prove the trace-character evaluation, the finite-
duality class identity, the DVR/norm transport, the unique normalized formal
coordinate, and the formal absolute-trace correction value.  What is still
absent from the imported interfaces is a map identifying the selected field
class's quadratic stationary phase with the formal residue point, namely a
theorem of the following shape:

  fieldPhase = absoluteTraceAddCharThreeUnits k psi0 formalPoint

for `fieldPhase = (psiE.character
  (-(q_c ^ 2 / ((2 : E) * xν))) : ℂ)`, after transporting the `q_c` class
through the truncated-DVR equivalence and replacing the norm uniformizer by
the cube.  This is not derivable from `qc_to_Q_finite_duality_class`: that
theorem identifies only the finite-duality quotient class, and the current
API has no evaluation map from that quotient to the formal Laurent residue.
No final field/formal equality is assumed in this file.
-/

end GL3LLC.StationaryFieldFormalBridge
