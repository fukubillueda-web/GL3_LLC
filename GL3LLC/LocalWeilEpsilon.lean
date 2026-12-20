import GL3LLC.ClassicalWeilFactors

/-!
# Epsilon induction with the computed Langlands constant

Inducing the trivial line gives the inflation of the finite permutation
representation. Its central value determines the scalar in the general
induction law. Comparing powers then recovers the Artin conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory MonomialInduction CubicNormalOverfield
open ClassicalArtinLocalConstants FiniteGaloisRepresentations
open CubicEmbeddingRepresentation CubicInductionConstant
open EpsilonPower ArtinTraceCharacter
open scoped Classical CubicNormalOverfield

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

def embeddingInflation : FDRep ℂ (W F) :=
  resRep (toClosureGroup F E) (embeddingRepresentation F E (overfield F E))

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension F E] in
theorem smooth_inflation : smooth F (embeddingInflation F E) := by
  obtain ⟨S, hS⟩ := projection_open_kernel F (overfield F E) (closureMap F E)
  refine ⟨S, fun g hg => ?_⟩
  change (embeddingRepresentation F E (overfield F E)).ρ
    (projection F (overfield F E) (closureMap F E) g) = 1
  rw [hS g hg, map_one]

/-- The linear equivalence takes the unit vector of a coset to the
single element supported at the corresponding embedding. -/
theorem induced_one_iso :
    Nonempty (induced F E 1 ≅ embeddingInflation F E) := by
  let D := frame F E
  let b := D.basis (lift E 1)
  let b' : Module.Basis (Points F E) ℂ (embeddingInflation F E) :=
    MonoidAlgebra.basis (Points F E) ℂ
  let e := b.equiv b' (Equiv.refl _)
  have hb (y : Points F E) : e (b y) = b' y := by
    exact b.equiv_apply y b' (Equiv.refl _)
  refine ⟨Action.mkIso e.toFGModuleCatIso fun g => ?_⟩
  ext : 1
  change e.toLinearMap.comp ((induced F E 1).ρ g) =
    ((embeddingInflation F E).ρ g).comp e.toLinearMap
  apply b.ext
  intro y
  have hperm : (embeddingInflation F E).ρ g (b' y) = b' (g • y) := by
    change (embeddingRepresentation F E (overfield F E)).ρ
      (toClosureGroup F E g) (MonoidAlgebra.basis (Points F E) ℂ y) =
        MonoidAlgebra.basis (Points F E) ℂ (g • y)
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply]
    exact embeddingRepresentation_single F E _ _ _ _
  have hshift : (induced F E 1).ρ g (b y) = b (g • y) := by
    change (D.rep (lift E 1)).ρ g (D.basis (lift E 1) y) = D.basis (lift E 1) _
    rw [D.rep_basis, lift_one, MonoidHom.one_apply, Units.val_one, one_smul]
  change e ((induced F E 1).ρ g (b y)) = (embeddingInflation F E).ρ g (e (b y))
  rw [hshift, hb, hb, hperm]

theorem central_induced_one (ψ : LocalAddCharData F) :
    central F (induced F E 1) ψ = langlandsConstant F E ψ := by
  obtain ⟨i⟩ := induced_one_iso F E
  have h := epsilon_iso F _ _ (smooth_induced F E 1) (smooth_inflation F E) i ψ (1/2)
  rw [epsilon_half, epsilon_half] at h
  apply Units.ext
  rw [h, embeddingInflation, toClosureGroup, central_finite, langlandsConstant,
    lambdaOver_eq_embeddings]

/-- Induction for any line over E with the actual finite-sum expression
and the constant already computed on the local normal closure. -/
theorem epsilon_induced (ψ : LocalAddCharData F) (χ : LocalQuasiCharData E)
    (Γ : AdmissibleGamma E χ (traceAddCharData F E ψ)) (s : ℂ) :
    epsilon F (induced F E χ.character) ψ s =
      (langlandsConstant F E ψ : ℂ) * lineEpsilon E χ (traceAddCharData F E ψ) Γ s := by
  obtain ⟨c, hc⟩ := line_induction F E ψ
  obtain ⟨Γ₀⟩ := AdmissibleGamma.exists_admissible (F := E)
    (χ := trivialQuasiCharData E) (ψ := traceAddCharData F E ψ)
  have h := hc (trivialQuasiCharData E) Γ₀ (1 / 2)
  rw [epsilon_half, lineEpsilon_one_half, mul_one] at h
  change (central F (induced F E 1) ψ : ℂ) = (c : ℂ) at h
  rw [central_induced_one] at h
  rw [hc χ Γ s, h]

theorem central_induced (ψ : LocalAddCharData F) (χ : LocalQuasiCharData E)
    (Γ : AdmissibleGamma E χ (traceAddCharData F E ψ)) :
    (central F (induced F E χ.character) ψ : ℂ) =
      (langlandsConstant F E ψ : ℂ) * deltaFinite χ (traceAddCharData F E ψ) Γ := by
  rw [← epsilon_half, epsilon_induced F E ψ χ Γ, lineEpsilon_half]

/-- In residue degree one the exponents agree without a residue-card
conversion factor. No conductor formula for induction is assumed. -/
theorem artin_induced_of_residueDegree_one (hres : residueDegree F E = 1)
    (ψ : LocalAddCharData F) (χ : LocalQuasiCharData E) :
    (artinConductor F (induced F E χ.character) : ℤ) +
      (Module.finrank F E : ℤ) * ψ.conductor =
        (χ.conductor : ℤ) + (traceAddCharData F E ψ).conductor := by
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := E)
    (χ := χ) (ψ := traceAddCharData F E ψ)
  refine exponent_recovery F (b := (langlandsConstant F E ψ : ℂ) *
    deltaFinite χ (traceAddCharData F E ψ) Γ)
    (central F (induced F E χ.character) ψ).ne_zero ?_
  intro s
  have h := epsilon_induced F E ψ χ Γ s
  rw [epsilon, induced_finrank, lineEpsilon, power_eq_of_residueDegree_one F E hres,
    ← mul_assoc] at h
  exact h

end
end GL3LLC.LocalWeil
