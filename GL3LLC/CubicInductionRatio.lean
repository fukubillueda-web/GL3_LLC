import GL3LLC.CubicInductionConstant

/-!
# The induction constant as a quotient of Artin root numbers

The numerator is the induced trivial line along restriction of scalars on
actual Galois groups. The denominator uses the trivial representation of
the trivial quotient over E and the actual trace character. We prove the
stabilizer calculation at the distinguished embedding before identifying
the numerator with the embedding representation.
-/

namespace GL3LLC.ClassicalInductionTransport

open CategoryTheory FiniteGaloisRepresentations

/-- Sharifi, *Abstract Algebra*, Proposition 13.6.4 and Example 13.6.7,
https://www.math.ucla.edu/~sharifi/notes/algebra-ch13.html .
This is the transitive-set formulation of Ind(1) ≅ ℂ[G/H]. The injection
identifies H with the stabilizer of x, so gH ↦ g • x identifies the left
coset set with X. The group and its action need not be faithful. -/
axiom ind_trivial_of_stabilizer
    {G H X : Type} [Group G] [Group H] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X]
    (i : H →* G) (hi : Function.Injective i) (x : X)
    (hstab : ∀ g : G, g • x = x ↔ ∃ h : H, i h = g) :
    Nonempty (indRep i (lineRep (1 : H →* ℂˣ)) ≅ permRep G X)

end GL3LLC.ClassicalInductionTransport

namespace GL3LLC.CubicInductionConstant

open CategoryTheory LanglandsFirstMainLemma FiniteGaloisRepresentations
open ClassicalArtinLocalConstants CubicEmbeddingRepresentation ArtinTraceCharacter
open scoped Classical

noncomputable section

variable (F E L : Type) [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]

/-- Fixing the inclusion E → L is equivalent to coming from Gal(L/E). -/
theorem embedding_stabilizer (g : L ≃ₐ[F] L) :
    g • IsScalarTower.toAlgHom F E L = IsScalarTower.toAlgHom F E L ↔
      ∃ h : L ≃ₐ[E] L, AlgEquiv.restrictScalarsHom F h = g := by
  constructor
  · intro hg
    let h : L ≃ₐ[E] L :=
      { g.toRingEquiv with
        commutes' := fun x => DFunLike.congr_fun hg x }
    exact ⟨h, by ext x; rfl⟩
  · rintro ⟨h, rfl⟩
    ext x
    exact h.commutes x

variable [Module.Finite F E] [Algebra.IsSeparable F E]
  [Module.Finite F L] [IsGalois F L]

omit [Algebra.IsSeparable F E] in
/-- The induced trivial line is the actual permutation representation
of the embeddings. This applies in every separable degree. -/
theorem ind_one_iso_embeddings :
    letI := Fintype.ofFinite (L ≃ₐ[F] L)
    Nonempty (indRep (AlgEquiv.restrictScalarsHom F)
      (lineRep (1 : (L ≃ₐ[E] L) →* ℂˣ)) ≅ embeddingRepresentation F E L) := by
  letI := Fintype.ofFinite (L ≃ₐ[F] L)
  exact ClassicalInductionTransport.ind_trivial_of_stabilizer
    (AlgEquiv.restrictScalarsHom F) (AlgEquiv.restrictScalarsHom_injective F)
    (IsScalarTower.toAlgHom F E L) (embedding_stabilizer F E L)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E]

/-- The quotient defining the Langlands constant, computed using L/F
in the numerator. The trivial line over E factors through Gal(E/E). -/
def lambdaOver (psi : LocalAddCharData F) : ℂˣ :=
  letI := Fintype.ofFinite (L ≃ₐ[F] L)
  rootNumber F L psi (indRep (AlgEquiv.restrictScalarsHom F)
    (lineRep (1 : (L ≃ₐ[E] L) →* ℂˣ))) /
    rootNumber E E (traceAddCharData F E psi) (lineRep (1 : (E ≃ₐ[E] E) →* ℂˣ))

theorem lambdaOver_eq_embeddings (psi : LocalAddCharData F) :
    lambdaOver F E L psi = rootNumber F L psi (embeddingRepresentation F E L) := by
  obtain ⟨iso⟩ := ind_one_iso_embeddings F E L
  unfold lambdaOver
  rw [ArtinRankOne.rootNumber_line_one, div_one]
  exact rootNumber_iso F L psi _ _ iso

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension F L]

/-- For every finite Galois local overfield the cubic induction ratio
is the root number of the actual sign character. -/
theorem lambdaOver_eq_sign (psi : LocalAddCharData F)
    (hchar : ringChar (ResidueField F) ≠ 2) (hdeg : Module.finrank F E = 3) :
    lambdaOver F E L psi =
      rootNumber F L psi (lineRep (permutationSign (L ≃ₐ[F] L) (E →ₐ[F] L))) := by
  have hu : IsUnit (2 : ringOfIntegers F) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
    change residueMap F (2 : ringOfIntegers F) ≠ 0
    rw [map_ofNat]
    exact Ring.two_ne_zero hchar
  have h2 : (2 : F) ≠ 0 := by
    simpa only [map_ofNat] using (hu.map (algebraMap (ringOfIntegers F) F)).ne_zero
  rw [lambdaOver_eq_embeddings]
  exact rootNumber_embeddings_eq_sign F L E psi h2 hdeg

end

end GL3LLC.CubicInductionConstant
