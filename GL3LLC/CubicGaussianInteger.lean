import GL3LLC.CubicGaussianTransport

/-! The manuscript Gaussian with its full integer parity parameter. -/

namespace GL3LLC.CubicGaussianInteger

open LanglandsFirstMainLemma

noncomputable def manuscriptGaussianInt
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (Psi : FiniteAddChar (ResidueField E)) (D a : ResidueField E) (n : ℤ) : ℂ :=
  letI := residueFieldFintype E
  if Even n then CubicQuadraticGauss.G (ResidueField E) Psi (D * a / 2) else 1

/-- The integer version agrees with the existing stationary Gaussian. -/
theorem manuscriptGaussianInt_natCast
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (Psi : FiniteAddChar (ResidueField E)) (D a : ResidueField E) (n : ℕ) :
    manuscriptGaussianInt E Psi D a (n : ℤ) =
      StationaryManuscriptGaussian.manuscriptGaussian E Psi D a n := by
  simp only [manuscriptGaussianInt, Int.even_coe_nat,
    StationaryManuscriptGaussian.manuscriptGaussian, CubicQuadraticGauss.G, residueCard]

/-- Compatible residue transport also covers negative parity indices. -/
theorem manuscriptGaussianInt_transport
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (r : ResidueField F ≃+* ResidueField E)
    (Psi : FiniteAddChar (ResidueField F)) (PsiE : FiniteAddChar (ResidueField E))
    (hPsi : ∀ x : ResidueField F, PsiE (r x) = Psi x)
    (D a : ResidueField E) (n : ℤ) :
    letI := residueFieldFintype F
    manuscriptGaussianInt E PsiE D a n =
      if Even n then CubicQuadraticGauss.G (ResidueField F) Psi
        (r.symm D * r.symm a / 2) else 1 := by
  letI := residueFieldFintype F
  letI := residueFieldFintype E
  have htwo : r (2 : ResidueField F) = (2 : ResidueField E) := by
    have h := r.map_add (1 : ResidueField F) 1
    simpa only [map_one, one_add_one_eq_two] using h
  have hcoef : D * a / 2 = r (r.symm D * r.symm a / 2) := by simp [htwo]
  unfold manuscriptGaussianInt
  rw [hcoef, CubicGaussianTransport.G_ringEquiv _ _ r Psi PsiE hPsi]

end GL3LLC.CubicGaussianInteger
