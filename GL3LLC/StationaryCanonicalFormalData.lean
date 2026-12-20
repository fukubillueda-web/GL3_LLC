import GL3LLC.StationarySharedCoefficientModel
import GL3LLC.StationaryScaledDenominatorPolynomial
import GL3LLC.CorrectionFieldJetsCanonical

/-!
# Formal stationary data from the canonical character jets

The exact conductors force the first canonical base and extension digits to
be nonzero.  Finite-field Frobenius then constructs the cube root `A`, and
the normalized coordinate `Q = C*A/D` has its required order.  No extra
normalization of the base residue character is needed.
-/

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryCanonicalFormalData

open GL3LLC.LocalCorrectionCharacter
open GL3LLC.CorrectionCharacter
open GL3LLC.CorrectionFieldJets
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryBaseExpansionOrder
open GL3LLC.StationarySharedCoefficientModel
open GL3LLC.StationaryScaledDenominatorPolynomial
open GL3LLC.StrictKappaTransportCompatibility

/-- Exact conductor gives the nonzero first canonical base digit, without
requiring its value to be normalized to one. -/
theorem canonicalBaseJetAtRadius_zero_ne_zero
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e) (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (hcond : psi.conductor = -1)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K)) :
    canonicalBaseJetAtRadius K e he h3 R hprec Psi hPsi psi hcond rho hrho
        ⟨0, Nat.zero_lt_succ R⟩ ≠ 0 := by
  unfold canonicalBaseJetAtRadius baseJetCoefficient
  apply teichScaledCoefficient_ne_zero_of_exact_conductor K Psi hPsi psi
  simp [hcond, hrho.ne_zero]

/-- Exact conductor gives the nonzero first canonical extension digit. -/
theorem canonicalExtensionJet_zero_ne_zero
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = ((3 * e : ℤ) : WithTop ℤ))
    (w R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (hcond : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    canonicalExtensionJet K e he h3 w R hprec Psi hPsi psi hcond pi hpi
        ⟨0, Nat.zero_lt_succ R⟩ ≠ 0 := by
  unfold canonicalExtensionJet extensionJetCoefficient
  apply teichScaledCoefficient_ne_zero_of_exact_conductor K Psi hPsi psi
  rw [hcond, ord_div, ord_pow, ord_pow, ord_uniformizer K hpi]
  simp
  exact congrArg (fun z : ℤ => (z : WithTop ℤ))
    (show (R : ℤ) - ((w : ℤ) + (R : ℤ)) = -(w : ℤ) by omega)

/-- The order calculation uses the product relation defining the normalized
coordinate, so no separate inverse-order or division-order API is needed. -/
theorem normalized_product_coordinate_order
    {k : Type*} [Field k]
    (w d : ℕ) (C A D Q : k⸨X⸩)
    (hC0 : C ≠ 0) (hA0 : A ≠ 0) (hD0 : D ≠ 0)
    (hCord : C.order = -(d : ℤ)) (hAord : A.order = 0)
    (hDord : D.order = (w : ℤ)) (hDQ : D * Q = C * A) :
    Q.order = -((w + d : ℕ) : ℤ) := by
  have hQ0 : Q ≠ 0 := by
    intro hzero
    have hCA0 : C * A = 0 := by simpa [hzero] using hDQ.symm
    exact mul_ne_zero hC0 hA0 hCA0
  have hord := congrArg HahnSeries.order hDQ
  rw [HahnSeries.order_mul hD0 hQ0, HahnSeries.order_mul hC0 hA0,
    hDord, hCord, hAord] at hord
  push_cast
  omega

/-- Construct the canonical character jets, the cube root of the transported
base jet, and the normalized coordinate for a prescribed nonzero `C` of
order `-d`.  The characters may in particular be the canonical absolute-trace
characters attached to a single character of `ZMod 3`. -/
theorem exists_canonical_formal_data
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (hcharE : CharP (ResidueField E) 3)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (r : ResidueField F ≃+* ResidueField E)
    (C : (ResidueField E)⸨X⸩) (hC0 : C ≠ 0) (hCord : C.order = -(d : ℤ)) :
    ∃ (W0 : (ResidueField F)⸨X⸩) (D A Q : (ResidueField E)⸨X⸩),
      W0 = finiteJet R
        (canonicalBaseJetAtRadius F e he h3F R hprec
          PsiF hPsiF psiF hcondF rho hrho) ∧
      D = shiftedFiniteJet (w : ℤ) R
        (canonicalExtensionJet E e he h3E w R hprec
          PsiE hPsiE psiE hcondE pi hpi) ∧
      D ≠ 0 ∧ D.order = (w : ℤ) ∧
      A ≠ 0 ∧ A.order = 0 ∧
      A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0) ∧
      Q = C * A / D ∧ D * Q = C * A ∧
      Q.order = -((w + d : ℕ) : ℤ) := by
  classical
  letI : CharP (ResidueField E) 3 := hcharE
  letI : Fintype (ResidueField E) := residueFieldFintype E
  let Wc := canonicalBaseJetAtRadius F e he h3F R hprec
    PsiF hPsiF psiF hcondF rho hrho
  let Dc := canonicalExtensionJet E e he h3E w R hprec
    PsiE hPsiE psiE hcondE pi hpi
  let W0 : (ResidueField F)⸨X⸩ := finiteJet R Wc
  let D : (ResidueField E)⸨X⸩ := shiftedFiniteJet (w : ℤ) R Dc
  have hWc0 : Wc ⟨0, Nat.zero_lt_succ R⟩ ≠ 0 :=
    canonicalBaseJetAtRadius_zero_ne_zero F e he h3F R hprec
      PsiF hPsiF psiF hcondF rho hrho
  have hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ ≠ 0 :=
    canonicalExtensionJet_zero_ne_zero E e he h3E w R hprec
      PsiE hPsiE psiE hcondE pi hpi
  have hDord : D.order = (w : ℤ) := shiftedFiniteJet_order (w : ℤ) R Dc hDc0
  have hjet0 : finiteJet R Dc ≠ (0 : (ResidueField E)⸨X⸩) := by
    apply HahnSeries.ne_zero_of_coeff_ne_zero
    rw [finiteJet_coeff_zero]
    exact hDc0
  have hD0 : D ≠ 0 := by
    dsimp [D, shiftedFiniteJet]
    exact mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) hjet0
  let b : Fin (R + 1) → ResidueField E := fun i => r (Wc i)
  have hb0 : b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0 := (map_ne_zero r).2 hWc0
  obtain ⟨A, hA⟩ := exists_cube_eq_finite_cubic_sum 0 (R + 1) b
  obtain ⟨hA0, hAord⟩ := cube_nonzero_and_order_of_finite_cubic_sum 0 R b hb0 A hA
  have hAord0 : A.order = 0 := by simpa using hAord
  have hAtarget : A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0) := by
    have htransport := residueLaurentTransport_dilate_shiftedFiniteJet r 0 R Wc
    simpa [W0, shiftedFiniteJet] using hA.trans htransport.symm
  let Q : (ResidueField E)⸨X⸩ := C * A / D
  have hDQ : D * Q = C * A := by
    dsimp [Q]
    exact mul_div_cancel₀ (C * A) hD0
  have hQord : Q.order = -((w + d : ℕ) : ℤ) :=
    normalized_product_coordinate_order w d C A D Q
      hC0 hA0 hD0 hCord hAord0 hDord hDQ
  exact ⟨W0, D, A, Q, rfl, rfl, hD0, hDord,
    hA0, hAord0, hAtarget, rfl, hDQ, hQord⟩

end GL3LLC.StationaryCanonicalFormalData
