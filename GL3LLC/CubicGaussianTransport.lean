import GL3LLC.CubicQuadraticGauss

/-! The literal normalized Gaussian is invariant under the compatible
residue-field isomorphism, including its positive square-root normalization. -/

namespace GL3LLC.CubicGaussianTransport

open LanglandsFirstMainLemma
open scoped BigOperators

theorem G_ringEquiv
    (k K : Type*) [Field k] [Field K] [Fintype k] [Fintype K]
    (r : k ≃+* K) (Psi : FiniteAddChar k) (Psi' : FiniteAddChar K)
    (hPsi : ∀ x : k, Psi' (r x) = Psi x) (z : k) :
    CubicQuadraticGauss.G K Psi' (r z) = CubicQuadraticGauss.G k Psi z := by
  have hcard : Fintype.card K = Fintype.card k :=
    (Fintype.card_congr r.toEquiv).symm
  have hsum : (∑ x : K, Psi' (r z * x ^ 2)) = ∑ x : k, Psi (z * x ^ 2) := by
    rw [← r.toEquiv.sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    change Psi' (r z * r x ^ 2) = Psi (z * x ^ 2)
    rw [← map_pow, ← map_mul, hPsi]
  simp only [CubicQuadraticGauss.G, hcard, hsum]

theorem manuscriptGaussian_transport
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (r : ResidueField F ≃+* ResidueField E)
    (Psi : FiniteAddChar (ResidueField F)) (Psi' : FiniteAddChar (ResidueField E))
    (hPsi : ∀ x : ResidueField F, Psi' (r x) = Psi x)
    (D a : ResidueField E) (n : ℕ) :
    letI := residueFieldFintype F
    StationaryManuscriptGaussian.manuscriptGaussian E Psi' D a n =
      if Even n then CubicQuadraticGauss.G (ResidueField F) Psi
        (r.symm D * r.symm a / 2) else 1 := by
  letI := residueFieldFintype F
  letI := residueFieldFintype E
  by_cases hn : Even n
  · rw [if_pos hn, CubicQuadraticGauss.manuscriptGaussian_even_eq_G E Psi' D a n hn]
    have htwo : r (2 : ResidueField F) = (2 : ResidueField E) := by
      have h := r.map_add (1 : ResidueField F) 1
      simpa only [map_one, one_add_one_eq_two] using h
    have hcoef : D * a / 2 = r (r.symm D * r.symm a / 2) := by
      simp [htwo]
    rw [hcoef]
    exact G_ringEquiv _ _ r Psi Psi' hPsi _
  · simp only [StationaryManuscriptGaussian.manuscriptGaussian, if_neg hn]

end GL3LLC.CubicGaussianTransport
