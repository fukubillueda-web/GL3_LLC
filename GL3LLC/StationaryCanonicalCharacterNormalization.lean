import GL3LLC.StationaryMonomialEvaluation
open LanglandsFirstMainLemma GL3LLC.CorrectionFieldJets
open GL3LLC.StationaryFieldFormalEvaluation
namespace GL3LLC.StationaryCanonicalCharacterNormalization
variable (F : Type*) [Field F] [CharZero F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (e : ℤ) (he : 0 < e) (h3 : ord F (3 : F) = (e : WithTop ℤ))
  (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
  (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
  (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
  (rho : ringOfIntegers F)
  (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
/-- The manuscript residue normalization makes the canonical base digit one. -/
theorem canonicalBaseJetAtRadius_zero_eq_one
    (hnormF : ∀ z : ResidueField F,
      (psiF.character (teichmuller F z : F) : ℂ) = PsiF z) :
    canonicalBaseJetAtRadius F e he h3 R hprec PsiF hPsiF psiF hcondF rho hrho
      ⟨0, Nat.zero_lt_succ R⟩ = 1 := by
  simpa [canonicalBaseJetAtRadius, hrho.ne_zero] using
    baseJetCoefficient_zero_eq_one F PsiF hPsiF psiF e he h3 hcondF hnormF
/-- Residue transport preserves the normalized first digit of Wc. -/
theorem transported_canonicalBaseJetAtRadius_zero_eq_one
    {k : Type*} [Semiring k] (r : ResidueField F →+* k)
    (hnormF : ∀ z : ResidueField F,
      (psiF.character (teichmuller F z : F) : ℂ) = PsiF z) :
    r (canonicalBaseJetAtRadius F e he h3 R hprec PsiF hPsiF psiF hcondF rho hrho
      ⟨0, Nat.zero_lt_succ R⟩) = 1 := by
  rw [canonicalBaseJetAtRadius_zero_eq_one F e he h3 R hprec
    PsiF hPsiF psiF hcondF rho hrho hnormF, map_one]
end GL3LLC.StationaryCanonicalCharacterNormalization
