import GL3LLC.StrictStationaryLaurentCoordinates

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma
open HahnSeries

namespace GL3LLC.StationaryEpsilonAssembly

open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.LaurentSupport
open GL3LLC.ManuscriptCorrectionCharacter
open GL3LLC.ResidualCharThree
open GL3LLC.StrictStationaryCoordinates
open GL3LLC.StrictStationaryFinal
open GL3LLC.StrictStationaryLaurentCoordinates

/-!
Legacy conditional coordinate-assembly interface. Its `stationary_sum` field
is a mathematical hypothesis, not a trusted classical theorem. The paper's
cubic stationary sum is now proved for actual continuous norm-twisted
characters and `deltaFinite` by
`StationaryCubicComplete.exists_cubic_stationary_sum_all_twists`, with the
actual residual Gaussian and every admissible denominator.

The generic scalar interface below is retained for existing clients. It does
not itself identify `stationarySum` or `commonFactor` with those actual
objects; the project no longer relies on treating the manuscript-owned
stationary-sum calculation as an external reference input.
-/
structure CitedCubicStationaryEpsilonInput
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E]
    [Module.Free F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (psiE : LocalAddCharData E)
    (psiF : LocalAddCharData F) (c : F)
    (m w d : ℕ) (j : ℤ) (xν : E)
    (stationarySum commonFactor : ℂ) where
  hm_pos : 0 < m
  hmw : 2 * w ≤ m
  hm3w : m < 3 * w
  hprime : ¬ 3 ∣ m
  hj : (j : ℤ) ≤ (d : ℤ) + 1
  hpsiF : psiF.conductor = -1
  hpsiE : psiE.conductor = (w : ℤ) - 1
  q_c : E
  hq_mem : q_c ∈ lattice E (-((w : ℤ) + (d : ℤ)))
  hq_dual : ∀ x : E, x ∈ lattice E j →
    psiE.character (q_c * x) =
      psiF.character (c * Algebra.norm F x)
  stationary_sum :
    stationarySum = commonFactor *
      (psiE.character (-(q_c ^ 2 / ((2 : E) * xν))) : ℂ)

/-!
This is the GL3-specific coordinate assembly.  The only field-side input
needed to reach the formal endpoint is the primitive evaluation supplied by
the finite-duality/Laurent-coordinate bridge: after `qc_to_Q_finite_duality_class`
identifies the coefficient classes, `hfield_of_class` evaluates the resulting
field phase at the formal point.  It is deliberately weaker than the desired
correction equality.
-/
theorem strict_stationary_correction_from_cited_input
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E]
    [Module.Free F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (psiE : LocalAddCharData E)
    (psiF : LocalAddCharData F) (c : F)
    (mN wN dN : ℕ) (j : ℤ) (xν : E)
    (stationarySum commonFactor : ℂ)
    (cited : CitedCubicStationaryEpsilonInput
      F E psiE psiF c mN wN dN j xν stationarySum commonFactor)
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0) (hAW : A ^ 3 = W)
    (Q : E)
    (hQ_mem : Q ∈ lattice E ((1 - (wN : ℤ)) - ((dN + 1 : ℕ) : ℤ)))
    (hQ_dual : ∀ x : E, x ∈ lattice E j →
      psiE.character (Q * x) = psiF.character (c * Algebra.norm F x))
    (fieldPhase : ℂ) (formalPoint : k)
    (hfield_of_class :
      latticeQuotientMk E
          (sub_le_sub_left cited.hj (1 - (wN : ℤ)))
          ⟨cited.q_c, by
            simpa [Nat.cast_add, sub_eq_add_neg, add_assoc, add_comm,
              add_left_comm] using cited.hq_mem⟩ =
        latticeQuotientMk E
          (sub_le_sub_left cited.hj (1 - (wN : ℤ)))
          ⟨Q, hQ_mem⟩ →
      fieldPhase =
        absoluteTraceAddCharThreeUnits k psi0 formalPoint)
    (hpoint : formalPoint =
      -logResidue
        (C ^ 2 * A ^ 2 /
          ((2 : k⸨X⸩) * phase m a C * D)))
    (hfieldPhase : fieldPhase =
      (psiE.character
        (-(cited.q_c ^ 2 / ((2 : E) * xν))) : ℂ)) :
    (psiE.character
        (-(cited.q_c ^ 2 / ((2 : E) * xν))) : ℂ) =
      (correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D) (phase m a C) : ℂ) ∧
    stationarySum = commonFactor *
      (correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D) (phase m a C) : ℂ) := by
  have hqc : ∀ x : E, x ∈ lattice E j →
      psiE.character (cited.q_c * x) = psiE.character (Q * x) := by
    intro x hx
    exact (cited.hq_dual x hx).trans (hQ_dual x hx).symm
  have hclass := qc_to_Q_finite_duality_class E psiE
    (wN : ℤ) (dN : ℤ) j cited.hpsiE cited.hj
    cited.q_c Q hqc
    (by simpa [Nat.cast_add, sub_eq_add_neg, add_assoc, add_comm,
      add_left_comm] using cited.hq_mem) hQ_mem
  have hfield : fieldPhase =
      absoluteTraceAddCharThreeUnits k psi0 formalPoint :=
    hfield_of_class hclass
  have hfield_to_correction :=
    field_formal_coordinate_value_of_primitive_evaluations
      psi0 m hm a ha A W C D hD hAW
      (absoluteTraceAddCharThreeUnits k psi0)
      fieldPhase formalPoint hfield hpoint rfl
  have hphase : fieldPhase =
      (correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D) (phase m a C) : ℂ) := by
    exact hfield_to_correction
  constructor
  · exact hfieldPhase.symm.trans hphase
  · calc
      stationarySum = commonFactor *
          (psiE.character
            (-(cited.q_c ^ 2 / ((2 : E) * xν))) : ℂ) :=
        cited.stationary_sum
      _ = commonFactor * fieldPhase := by rw [hfieldPhase]
      _ = commonFactor *
          (correctionValue (absoluteTraceAddCharThreeUnits k psi0)
            (actualNegativeCorrectionCoefficient m a W D) (phase m a C) : ℂ) := by
        rw [hphase]

/-!
The same conclusion with the Laurent-coordinate side made explicit.  This
small wrapper records the cubic dilation identity used when the formal
representative is written as `Q = C*A/D`; it is separate from the cited
stationary theorem and is not an assumption about the final correction.
-/
theorem normalized_coordinate_cube_for_stationary_assembly
    {k : Type*} [Field k] [CharP k 3]
    (A C D W cform : k⸨X⸩)
    (hA : A ^ 3 = W) (hC : C ^ 3 = cform) (hD : D ≠ 0) :
    (normalizedCubicCoordinate A C D) ^ 3 = cform * W / D ^ 3 := by
  exact normalizedCubicCoordinate_cube A C D W cform hA hC hD

end GL3LLC.StationaryEpsilonAssembly
