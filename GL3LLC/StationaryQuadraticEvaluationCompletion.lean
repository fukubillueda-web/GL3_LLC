import GL3LLC.StationaryMonomialEvaluation
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries
open HahnSeries

namespace GL3LLC.StationaryQuadraticEvaluationCompletion

set_option maxHeartbeats 20000000

open GL3LLC.CorrectionCharacter
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.LaurentSupport
open GL3LLC.ResidualCharThree
open GL3LLC.TruncatedCorrection
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryCorrection

private theorem three_mul_pos_of_pos {e : ℤ} (he : 0 < e) : 0 < 3 * e := by
  omega

private theorem radius_succ_le_three_mul {e : ℤ} {R : ℕ}
    (he : 0 < e) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e) :
    ((R + 1 : ℕ) : ℤ) ≤ 3 * e := by
  omega

noncomputable def truncatedDVRMap
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : ℤ) : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    (ringOfIntegers K ⧸
        IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (R + 1)) →
      (PowerSeries (ResidueField K) ⧸
        truncationIdeal (ResidueField K) (R + 1)) :=
  truncatedDVREquiv K (3 * e) (three_mul_pos_of_pos he) h3 (R + 1)
    (Nat.succ_pos R) (radius_succ_le_three_mul he hprec) pi hpi

/-! A quotient-coordinate form of the field/formal evaluation theorem.  In
contrast with `localAddChar_eq_logResidue_of_formal_truncation`, its input is
the intrinsic equality in the truncated DVR rather than a chosen polynomial
representative. -/

set_option maxHeartbeats 8000000 in
theorem localAddChar_eq_logResidue_of_truncated_coordinate
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (hcond : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (y : K) (z : ringOfIntegers K)
    (hz : (z : K) = y * (pi : K) ^ (w + R))
    (Y : (ResidueField K)⸨X⸩)
    (hcoord :
      truncatedDVRMap K e he h3 R hprec pi hpi
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (R + 1)) z) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField K) (R + 1))
          (scaledLaurentPowerSeries (w + R) Y)) :
    (psi.character y : ℂ) =
      (Psi (logResidue
        (shiftedFiniteJet (w : ℤ) R
          (canonicalExtensionJet K e he h3 w R hprec
            Psi hPsi psi hcond pi hpi) * Y)) : ℂ) := by
  obtain ⟨p, hp, hdiff⟩ :=
    exists_ringPolynomial_congruent_to_integral
      K (3 * e) (by omega) h3 (R + 1) (by omega) (by omega) pi hpi z
  let I := IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (R + 1)
  let J := truncationIdeal (ResidueField K) (R + 1)
  let T := truncatedDVRMap K e he h3 R hprec pi hpi
  have hmk :
      Ideal.Quotient.mk I z =
        Ideal.Quotient.mk I
          (ringPolynomialOfPolynomial K (R + 1) pi p) := by
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hdiff
  have hcoordp :
      T (Ideal.Quotient.mk I z) =
        Ideal.Quotient.mk J (p : PowerSeries (ResidueField K)) := by
    calc
      T (Ideal.Quotient.mk I z) =
          T (Ideal.Quotient.mk I
            (ringPolynomialOfPolynomial K (R + 1) pi p)) := by
              exact congrArg T hmk
      _ = Ideal.Quotient.mk J (p : PowerSeries (ResidueField K)) := by
            simpa [I, J, T, truncatedDVRMap] using
              truncatedDVREquiv_ringPolynomialOfPolynomial
                K (3 * e) (by omega) h3 (R + 1) (by omega) (by omega)
                  pi hpi p hp
  have hquot :
      Ideal.Quotient.mk J (scaledLaurentPowerSeries (w + R) Y) =
        Ideal.Quotient.mk J (p : PowerSeries (ResidueField K)) := by
    have hc :
        T (Ideal.Quotient.mk I z) =
          Ideal.Quotient.mk J (scaledLaurentPowerSeries (w + R) Y) := by
      simpa [I, J, T] using hcoord
    exact hc.symm.trans hcoordp
  have hpiord : ord K (pi : K) = (1 : WithTop ℤ) := ord_uniformizer K hpi
  have hpi0 : (pi : K) ≠ 0 :=
    (ord_ne_top_iff K).1 (by rw [hpiord]; simp)
  have hnum :
      (z : K) -
        (ringPolynomialOfPolynomial K (R + 1) pi p : K) ∈
          lattice K ((R + 1 : ℕ) : ℤ) := by
    exact (mem_maximalIdeal_pow_iff_mem_lattice K (R + 1)
      (z - ringPolynomialOfPolynomial K (R + 1) pi p)).1 hdiff
  have hinv :
      ((pi : K) ^ (w + R))⁻¹ ∈
        lattice K (-((w + R : ℕ) : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_pow, hpiord]
    simp
  have hscaled :
      (((z : K) -
          (ringPolynomialOfPolynomial K (R + 1) pi p : K)) *
        ((pi : K) ^ (w + R))⁻¹) ∈
          lattice K (1 - (w : ℤ)) := by
    have hmul := mul_mem_lattice K hnum hinv
    have hdepth :
        ((R + 1 : ℕ) : ℤ) + (-((w + R : ℕ) : ℤ)) =
          1 - (w : ℤ) := by
      push_cast
      ring
    rw [hdepth] at hmul
    exact hmul
  rw [hz] at hscaled
  have hid :
      (y * (pi : K) ^ (w + R) -
          (ringPolynomialOfPolynomial K (R + 1) pi p : K)) *
          ((pi : K) ^ (w + R))⁻¹ =
        y -
          (ringPolynomialOfPolynomial K (R + 1) pi p : K) /
            (pi : K) ^ (w + R) := by
    field_simp [hpi0]
  rw [hid] at hscaled
  exact localAddChar_eq_logResidue_of_common_polynomial
    K e he h3 w R hprec Psi hPsi psi hcond pi hpi y p hscaled Y
      (by simpa [J] using hquot)

/-! The remaining normalized-cubic quadratic evaluation.  The field
representative is the concrete finite Laurent selection from
`StationaryMonomialEvaluation`; `hcoord` says exactly that its quadratic
phase, after using the concrete `xnu`, has the indicated truncated Laurent
coordinate.  No character equality and no equality between a field element
and a Laurent series is assumed. -/

set_option maxHeartbeats 3000000 in
theorem selectedQFieldAtRadius_quadratic_phase_evaluation
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [CharP (ResidueField E) 3]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d j R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsi : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiE : LocalAddCharData E)
    (hcond : psiE.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : ResidueField E) (ha : a ≠ 0)
    (D Q C A : (ResidueField E)⸨X⸩)
    (hD : D ≠ 0)
    (hDcoord : D = shiftedFiniteJet (w : ℤ) R
      (canonicalExtensionJet E e he h3 w R hprec
        (absoluteTraceAddCharThree (ResidueField E) psi0) hPsi
        psiE hcond pi hpi))
    (hDQ : D * Q = C * A)
    (xnu : E)
    (zPhase : ringOfIntegers E)
    (hzPhase :
      (zPhase : E) =
        (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
            ((2 : E) * xnu))) * (pi : E) ^ (w + R))
    (hcoord :
      truncatedDVRMap E e he h3 R hprec pi hpi
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1))
            zPhase) =
        Ideal.Quotient.mk
          (truncationIdeal (ResidueField E) (R + 1))
            (scaledLaurentPowerSeries (w + R)
              (-(Q ^ 2 /
              ((2 : (ResidueField E)⸨X⸩) * GL3LLC.FormalResidue.phase m a C))))) :
    (psiE.character
        (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
          ((2 : E) * xnu))) : ℂ) =
      (absoluteTraceAddCharThreeUnits (ResidueField E) psi0
        (-logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : (ResidueField E)⸨X⸩) * GL3LLC.FormalResidue.phase m a C * D))) : ℂ) := by
  let Y : (ResidueField E)⸨X⸩ :=
    -(Q ^ 2 / ((2 : (ResidueField E)⸨X⸩) * GL3LLC.FormalResidue.phase m a C))
  have hfield := localAddChar_eq_logResidue_of_truncated_coordinate
    E e he h3 w R hprec
      (absoluteTraceAddCharThree (ResidueField E) psi0) hPsi
      psiE hcond pi hpi
      (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
        ((2 : E) * xnu))) zPhase hzPhase Y
      (by simpa [Y] using hcoord)
  have hphase : GL3LLC.FormalResidue.phase m a C ≠ 0 :=
    GL3LLC.FormalResidue.phase_ne_zero m hm a ha C
  have htwo : (2 : (ResidueField E)⸨X⸩) ≠ 0 := by
    letI : CharP ((ResidueField E)⸨X⸩) 3 :=
      CharP.of_ringHom_of_ne_zero (HahnSeries.C : ResidueField E →+* (ResidueField E)⸨X⸩)
        3 (by norm_num)
    have hthree : ((3 : ℕ) : (ResidueField E)⸨X⸩) = 0 :=
      CharP.cast_eq_zero ((ResidueField E)⸨X⸩) 3
    have hsplit : (2 : (ResidueField E)⸨X⸩) + 1 = 0 := by
      calc
        (2 : (ResidueField E)⸨X⸩) + 1 = ((3 : ℕ) : (ResidueField E)⸨X⸩) := by norm_num
        _ = 0 := hthree
    intro htwo
    rw [htwo, zero_add] at hsplit
    exact one_ne_zero hsplit
  have hformal :
      shiftedFiniteJet (w : ℤ) R
          (canonicalExtensionJet E e he h3 w R hprec
            (absoluteTraceAddCharThree (ResidueField E) psi0) hPsi
            psiE hcond pi hpi) * Y =
        -(C ^ 2 * A ^ 2 /
          ((2 : (ResidueField E)⸨X⸩) * GL3LLC.FormalResidue.phase m a C * D)) := by
    rw [← hDcoord]
    dsimp [Y]
    have hnum : C ^ 2 * A ^ 2 = (D * Q) ^ 2 := by
      rw [← mul_pow, ← hDQ, mul_pow]
    rw [hnum]
    field_simp [hD, hphase, htwo] <;> ring
  rw [hformal] at hfield
  rw [GL3LLC.FormalResidue.logResidue_neg] at hfield
  have hfield' :
      (psiE.character
        (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
          ((2 : E) * xnu))) : ℂ) =
        (absoluteTraceAddCharThreeUnits (ResidueField E) psi0
          (-logResidue
            (C ^ 2 * A ^ 2 /
              ((2 : (ResidueField E)⸨X⸩) *
                GL3LLC.FormalResidue.phase m a C * D))) : ℂ) := by
    simpa [GL3LLC.ResidualCharThree.absoluteTraceAddCharThreeUnits] using hfield
  exact hfield'

/-! Correction-value form of the same result. -/

theorem selectedQFieldAtRadius_quadratic_phase_eq_correctionValue
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [CharP (ResidueField E) 3]
    [Fintype (ResidueField E)]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d j R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsi : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiE : LocalAddCharData E)
    (hcond : psiE.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : ResidueField E) (ha : a ≠ 0)
    (D Q C A W : (ResidueField E)⸨X⸩)
    (hD : D ≠ 0)
    (hDcoord : D = shiftedFiniteJet (w : ℤ) R
      (canonicalExtensionJet E e he h3 w R hprec
        (absoluteTraceAddCharThree (ResidueField E) psi0) hPsi
        psiE hcond pi hpi))
    (hDQ : D * Q = C * A)
    (hAW : A ^ 3 = W)
    (xnu : E)
    (zPhase : ringOfIntegers E)
    (hzPhase :
      (zPhase : E) =
        (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
            ((2 : E) * xnu))) * (pi : E) ^ (w + R))
    (hcoord :
      truncatedDVRMap E e he h3 R hprec pi hpi
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1))
            zPhase) =
        Ideal.Quotient.mk
          (truncationIdeal (ResidueField E) (R + 1))
            (scaledLaurentPowerSeries (w + R)
              (-(Q ^ 2 /
              ((2 : (ResidueField E)⸨X⸩) * GL3LLC.FormalResidue.phase m a C))))) :
    (psiE.character
        (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
          ((2 : E) * xnu))) : ℂ) =
      (correctionValue
        (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
        (actualNegativeCorrectionCoefficient m a W D)
        (GL3LLC.FormalResidue.phase m a C) : ℂ) := by
  have hphase := selectedQFieldAtRadius_quadratic_phase_evaluation
    E e he h3 w d j R hprec psi0 hPsi psiE hcond pi hpi
      m hm a ha D Q C A hD hDcoord hDQ xnu zPhase hzPhase hcoord
  have hcorrection :=
    stationaryCorrection_residue_bridge_absoluteTrace
      psi0 m hm a ha A W C D hD hAW
  exact hphase.trans (congrArg (fun z : ℂˣ => (z : ℂ)) hcorrection.symm)

end GL3LLC.StationaryQuadraticEvaluationCompletion
