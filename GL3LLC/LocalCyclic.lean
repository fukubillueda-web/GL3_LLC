import GL3LLC.LocalPair

/-!
# The cubic unramified Weil calculation over any residue field

Only the cyclic summand of the permutation decomposition enters the proof.
-/
open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil.LocalCyclic

open MonomialInduction CubicInductionConstant EpsilonPower ArtinTraceCharacter
open FiniteGaloisRepresentations ClassicalArtinLocalConstants
open ArtinRankOne ClassicalThreePointRepresentations CubicEmbeddingRepresentation
open CubicNormalOverfield
open scoped Classical CubicNormalOverfield

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]

theorem cyclic_cubic_lambda (hdeg : Module.finrank F L = 3) (ψ : LocalAddCharData F) :
    (langlandsConstant F L ψ : ℂ) = 1 := by
  let K := overfield F L
  letI := Fintype.ofFinite (K ≃ₐ[F] K)
  have hs := permutationSign_eq_one_of_odd F L K (by rw [hdeg]; decide)
  obtain ⟨η,hη,⟨i⟩⟩ := (three_point_representation_decomposition (K ≃ₐ[F] K)
    (L →ₐ[F] K) (card_embeddings_eq_three F L K hdeg)).1 hs
  unfold langlandsConstant
  rw [lambdaOver_eq_embeddings, embeddingRepresentation, rootNumber_iso F K ψ _ _ i,
    rootNumber_sum, rootNumber_sum, rootNumber_line_mul_inverse_eq_one F K ψ η hη,
    rootNumber_line_one, mul_one]
  rfl

/-- The twisted epsilon factor for the unramified cubic family. The
character formula in fact uses only that the cubic extension is Galois. -/
theorem unramified_cubic_epsilon (hdeg : Module.finrank F L = 3)
    (_hres : residueDegree F L = 3)
    (ψ : LocalAddCharData F) (ξ : ContinuousQuasiChar L) (ν : ContinuousQuasiChar F)
    (Γ : AdmissibleGamma L (canonicalLocalQuasiCharData L (ξ * ν.compNorm))
      (traceAddCharData F L ψ)) (s : ℂ) :
    epsilon F (twist (induced F L ξ) (lift F ν)) ψ s =
      lineEpsilon L (canonicalLocalQuasiCharData L (ξ * ν.compNorm))
        (traceAddCharData F L ψ) Γ s := by
  let χ := canonicalLocalQuasiCharData L (ξ * ν.compNorm)
  obtain ⟨i⟩ := twist_induced F L ξ ν
  rw [epsilon_iso F _ _ (smooth_twist F _ _ (smooth_induced F L ξ))
    (smooth_induced F L χ.character) i, epsilon_induced F L ψ χ Γ,
    cyclic_cubic_lambda F L hdeg ψ, one_mul]

/-- The conductor of an irreducible unramified cubic induction is measured
in the base residue cardinality, giving three times the inducing Swan. -/
theorem unramified_cubic_swan (hdeg : Module.finrank F L = 3)
    (hres : residueDegree F L = 3)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (ξ : LocalQuasiCharData L)
    (hξ : 0 < ξ.conductor) (hi : Irreducible F (induced F L ξ.character)) :
    swan F (induced F L ξ.character) = 3 * (ξ.conductor - 1) := by
  have hunr : ramificationIndex F L = 1 := by
    rw [finrank_eq_ramificationIndex_mul_residueDegree, hres] at hdeg
    omega
  have hc := unramified_trace_conductor F L hunr ψ hψ
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := L) (χ := ξ) (ψ := traceAddCharData F L ψ)
  have he (s : ℂ) : epsilon F (induced F L ξ.character) ψ s =
      deltaFinite ξ (traceAddCharData F L ψ) Γ *
        power F ((3 * (ξ.conductor - 1) : ℕ) : ℤ) s := by
    rw [epsilon_induced F L ψ ξ Γ, cyclic_cubic_lambda F L hdeg ψ, one_mul,
      lineEpsilon, power_residueDegree F L, hres, hc]
    congr 2
    omega
  have ha := artin_of_power F _ ψ hψ _ (3 * (ξ.conductor - 1)) he
  rw [swan_of_irreducible F _ hi (by rw [induced_finrank, hdeg]; decide), ha,
    Nat.add_sub_cancel]

end GL3LLC.LocalWeil.LocalCyclic
