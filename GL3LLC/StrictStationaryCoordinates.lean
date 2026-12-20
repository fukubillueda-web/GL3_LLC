import GL3LLC.StrictStationaryFinal
import GL3LLC.CubicDifferent

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma
open HahnSeries

namespace GL3LLC.StrictStationaryCoordinates

open GL3LLC.CorrectionCharacter
open GL3LLC.CorrectionFieldJets
open GL3LLC.FormalResidue
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ManuscriptCorrectionCharacter
open GL3LLC.LaurentSupport
open GL3LLC.ResidualCharThree
open GL3LLC.CubicDifferent
open GL3LLC.StrictStationaryFinal

/-!
This file contains only the finite-precision field/formal-coordinate bridge.
The stationary-sum identity remains an external input.  In particular, the
representative-independence lemma below is a calculation in the conductor
lattice, and the norm replacement is obtained from the cubic different bound.
-/

/-- The quadratic stationary correction is unchanged when a strict norm-dual
representative is changed by its finite-duality kernel.

The hypotheses expose the two numerical inequalities used in the manuscript:
`j ≤ S-w-d` and `ord(xν) = -S`.  Thus this result does not identify two
representatives by fiat; it proves that their *evaluations* agree at the
conductor precision. -/
theorem strict_qc_representative_character_independent
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E)
    (w j : ℤ)
    (hcond : psiE.conductor = w - 1)
    (q q' x : E)
    (hdelta : q' - q ∈ lattice E (1 - w - j))
    (hx : x ∈ lattice E j) :
    psiE.character (q' * x) = psiE.character (q * x) := by
  have hprod : (q' - q) * x ∈ lattice E ((1 - w - j) + j) := by
    exact mul_mem_lattice E hdelta hx
  have hprod' : (q' - q) * x ∈ lattice E (1 - w) := by
    have hle : (1 - w : ℤ) ≤ (1 - w - j) + j := by omega
    exact lattice_antitone E hle hprod
  have hdepthconductor : -psiE.conductor ≤ (1 - w : ℤ) := by
    rw [hcond]
    omega
  have htriv := psiE.isConductor.trivialOnLattice_iff.mpr
    hdepthconductor ((q' - q) * x) hprod'
  rw [show q' * x = q * x + (q' - q) * x by ring,
    ContinuousAddChar.map_add_eq_mul, htriv, mul_one]

theorem strict_qc_quadratic_correction_independent
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E)
    (w d S j : ℤ)
    (hcond : psiE.conductor = w - 1)
    (q q' xnu : E)
    (hq : q ∈ lattice E (-(w + d)))
    (hq' : q' ∈ lattice E (-(w + d)))
    (hdelta : q' - q ∈ lattice E (1 - w - j))
    (hxnu : ord E xnu = ((-S : ℤ) : WithTop ℤ))
    (h2 : ord E (2 : E) = (0 : WithTop ℤ))
    (hj : j ≤ S - w - d) :
    psiE.character (q' ^ 2 / ((2 : E) * xnu)) =
      psiE.character (q ^ 2 / ((2 : E) * xnu)) := by
  have hxnu0 : xnu ≠ 0 := by
    intro hz
    have htop : ord E xnu = (⊤ : WithTop ℤ) := by simp [hz]
    rw [hxnu] at htop
    exact (by simp : ((-S : ℤ) : WithTop ℤ) ≠ ⊤) htop
  have h2ne : (2 : E) ≠ 0 := by
    intro hz
    rw [hz] at h2
    simp at h2
  have hsum : q' + q ∈ lattice E (-(w + d)) := by
    exact add_mem_lattice E hq' hq
  have hsq : q' ^ 2 - q ^ 2 ∈
      lattice E ((1 - w - j) + (-(w + d))) := by
    rw [show q' ^ 2 - q ^ 2 = (q' - q) * (q' + q) by ring]
    exact mul_mem_lattice E hdelta hsum
  have hinv : ((2 : E) * xnu)⁻¹ ∈ lattice E S := by
    rw [mem_lattice, ord_inv, ord_mul, h2, hxnu]
    simp
  have hprod : (q' ^ 2 - q ^ 2) * ((2 : E) * xnu)⁻¹ ∈
      lattice E ((1 - w - j) + (-(w + d)) + S) := by
    exact mul_mem_lattice E hsq hinv
  have hdepth : 1 - w ≤ (1 - w - j) + (-(w + d)) + S := by
    have hj' : j + w + d ≤ S := by omega
    have hgap : 0 ≤ S - w - d - j := by omega
    omega
  have hprod' : (q' ^ 2 - q ^ 2) * ((2 : E) * xnu)⁻¹ ∈
      lattice E (1 - w) :=
    lattice_antitone E hdepth hprod
  have htriv : psiE.character
      ((q' ^ 2 - q ^ 2) * ((2 : E) * xnu)⁻¹) = 1 := by
    have hdepthconductor : -psiE.conductor ≤ (1 - w : ℤ) := by
      rw [hcond]
      omega
    exact psiE.isConductor.trivialOnLattice_iff.mpr hdepthconductor _ hprod'
  have hdiff : q' ^ 2 / ((2 : E) * xnu) -
      q ^ 2 / ((2 : E) * xnu) =
      (q' ^ 2 - q ^ 2) * ((2 : E) * xnu)⁻¹ := by
    field_simp [h2ne, hxnu0]
  rw [show q' ^ 2 / ((2 : E) * xnu) =
      q ^ 2 / ((2 : E) * xnu) +
        (q' ^ 2 / ((2 : E) * xnu) - q ^ 2 / ((2 : E) * xnu)) by ring,
    hdiff, ContinuousAddChar.map_add_eq_mul, htriv, mul_one]

/-- The normalized norm of a cubic uniformizer can be replaced by its cube at
the exact correction-character depth.  The proof uses the derivative/different
bound to obtain the error depth and then invokes the already established
truncated-DVR congruence theorem. -/
theorem norm_uniformizer_replacement_at_correction_depth
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Module.Free F E] [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (d : ℤ)
    (hderiv :
      ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ))
    (w m : ℕ) (hlo : 2 * w < m) (hhi : m < 3 * w)
    (hwd : (w : ℤ) = d - 2)
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ)) :
    ∃ rho : ringOfIntegers F,
      (ValuativeRel.valuation F).IsUniformizer (rho : F) ∧
      algebraMap (ringOfIntegers F) (ringOfIntegers E) rho - pi ^ 3 ∈
        IsLocalRing.maximalIdeal (ringOfIntegers E) ^
          (correctionDepth w m + 1) := by
  obtain ⟨eF, d0, h3F, hd0, _, hbound, hnormbound⟩ :=
    cubic_different_norm_depth F E hdegree hres hchar h3ne pi hpi
  have hd_eq : d = d0 := by
    apply WithTop.coe_injective
    exact hderiv.symm.trans hd0
  have hw_bound : (w : ℤ) ≤ 3 * eF := by
    rw [hwd, hd_eq]
    exact hbound
  have hn : 0 < correctionDepth w m + 1 := by
    dsimp [correctionDepth]
    omega
  have hnw : correctionDepth w m + 1 ≤ w :=
    (correction_depth_strictly_below_w hlo hhi).2
  have hboundN :
      (((correctionDepth w m + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
        ord E (algebraMap F E (Algebra.norm F (pi : E)) /
          (pi : E) ^ 3 - 1) := by
    have hwtop : ((w : ℤ) : WithTop ℤ) ≤
        ord E (algebraMap F E (Algebra.norm F (pi : E)) /
          (pi : E) ^ 3 - 1) := by
      rw [hwd, hd_eq]
      exact_mod_cast hnormbound
    have hNtop :
        (((correctionDepth w m + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
          ((w : ℤ) : WithTop ℤ) := by
      exact_mod_cast (show correctionDepth w m + 1 ≤ w from hnw)
    exact hNtop.trans hwtop
  exact norm_uniformizer_congruent_at_precision F E hres pi hpi
    (correctionDepth w m + 1) hn hboundN

/-- The normalized norm error itself lies in the `w`-th valuation lattice.
This is the field-level finite-precision statement behind the replacement of
`Nm(pi_E)` by `pi_E^3`. -/
theorem norm_uniformizer_ratio_mem_lattice_at_different_depth
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Module.Free F E] [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (d w : ℤ)
    (hwd : w = d - 2)
    (hderiv :
      ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ)) :
    algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3 - 1 ∈
      lattice E w := by
  obtain ⟨eF, d0, h3F, hd0, _, _, hnormbound⟩ :=
    cubic_different_norm_depth F E hdegree hres hchar h3ne pi hpi
  have hd_eq : d = d0 := by
    apply WithTop.coe_injective
    exact hderiv.symm.trans hd0
  rw [mem_lattice, hwd, hd_eq]
  exact hnormbound

/-!
The remaining manuscript sentence is a coordinate-map statement: it compares
the finite-duality class of `q_c` with the Laurent representative `Q=C*A/D`.
The next theorem packages only the *formal* consequence of that coordinate
comparison.  Its hypotheses are the two primitive coordinate evaluations, not
the desired final equality; the algebraic residue identity is proved by
`formal_cubic_residue` in `GL3LLC.FormalResidue`.
-/
theorem field_formal_coordinate_value_of_primitive_evaluations
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0) (hAW : A ^ 3 = W)
    (Psi : AddChar k ℂˣ)
    (fieldPhase : ℂ) (formalPoint : k)
    (hfield : fieldPhase = Psi formalPoint)
    (hpoint : formalPoint =
      -logResidue
        (C ^ 2 * A ^ 2 /
          ((2 : k⸨X⸩) * phase m a C * D)))
    (hPsi : Psi = absoluteTraceAddCharThreeUnits k psi0) :
    fieldPhase = correctionValue
      (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D) (phase m a C) := by
  have hfield' : fieldPhase =
      (absoluteTraceAddCharThreeUnits k psi0 formalPoint : ℂ) := by
    simpa [hPsi] using hfield
  have hformal :=
    StationaryCorrection.stationaryCorrection_residue_bridge_absoluteTrace
      psi0 m hm a ha A W C D hD hAW
  have hformal' := congrArg (fun z : ℂˣ => (z : ℂ)) hformal.symm
  calc
    fieldPhase =
        (absoluteTraceAddCharThreeUnits k psi0 formalPoint : ℂ) := hfield'
    _ = absoluteTraceAddCharThreeUnits k psi0
        (-logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : k⸨X⸩) * phase m a C * D))) := by rw [hpoint]
    _ = (correctionValue
        (absoluteTraceAddCharThreeUnits k psi0)
          (actualNegativeCorrectionCoefficient m a W D)
          (phase m a C) : ℂ) := by
      simpa using hformal'

end GL3LLC.StrictStationaryCoordinates
