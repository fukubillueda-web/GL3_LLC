import GL3LLC.ClassicalArtinLocalConstants
import GL3LLC.ClassicalQuadraticNormCharacter
import GL3LLC.CubicEmbeddingRepresentation
import Mathlib.RingTheory.Discriminant

/-!
# General finite reciprocity compatibilities

Conjugation naturality is the finite form of local reciprocity naturality:
Langlands, On the Functional Equation of the Artin L-functions, Section 1,
printed pp. 1-3; compare Sharifi, Algebraic Number Theory, Theorem 9.2.2
and Proposition 9.2.7. We use the single Langlands-compatible convention
fixed in ClassicalArtinLocalConstants, without identifying Frobenius choices.

For the second input, Serre, L'invariant de Witt de la forme Tr(x^2),
Commentarii Mathematici Helvetici 59 (1984), Section 1.4, printed p. 653,
identifies the discriminant Kummer character with the sign of the actual
permutation action on embeddings. Quadratic local reciprocity identifies
its pullback with the quadratic norm character (Sharifi, Definition 9.3.2
and Proposition 9.3.4(b)). Reversing reciprocity does not alter a quadratic
character. Both sources have been checked at these statements.
https://www.college-de-france.fr/media/jean-pierre-serre/UPL4088637057849025347_Serre_CMH_Trx2.pdf
https://www.math.ucla.edu/~sharifi/notes/algnum-ch09.html

Neither input involves epsilon factors, cubic degree, or a lambda identity.
-/

namespace GL3LLC.ClassicalFiniteReciprocity

open LanglandsFirstMainLemma ClassicalArtinLocalConstants FiniteGaloisRepresentations
open scoped Classical

/-- Classical naturality under actual field conjugation. Both the field
map and the conjugation map are required to commute with the actual tower. -/
axiom reciprocityCharacter_conjugation
    (F T L : Type) [Field F] [Field T] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [Algebra F T] [Algebra T L] [Algebra F L] [IsScalarTower F T L]
    [ValuativeExtension F T] [Module.Finite F T]
    [Module.Finite F L] [Module.Finite T L] [IsGalois F L] [IsGalois T L]
    (g : L ≃ₐ[F] L) (t : T ≃ₐ[F] T)
    (c : (L ≃ₐ[T] L) →* (L ≃ₐ[T] L))
    (ht : ∀ x : T, g (algebraMap T L x) = algebraMap T L (t x))
    (hc : ∀ h : L ≃ₐ[T] L,
      AlgEquiv.restrictScalarsHom F (c h) =
        g * AlgEquiv.restrictScalarsHom F h * g⁻¹)
    (chi : (L ≃ₐ[T] L) →* ℂˣ) (u : Tˣ) :
    reciprocityCharacter T L chi (Units.map t.toMonoidHom u) =
      reciprocityCharacter T L (chi.comp c) u

/-- The standard discriminant/sign identification and quadratic local
reciprocity, for any finite separable extension and any actual basis. -/
axiom reciprocity_sign_eq_quadraticNormCharacter
    (F E L : Type) [Field F] [Field E] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    [Module.Finite F L] [IsGalois F L]
    (hchar : ringChar (ResidueField F) ≠ 2)
    (i : Type) [Fintype i] (b : Module.Basis i F E) :
    reciprocityCharacter F L (permutationSign (L ≃ₐ[F] L) (E →ₐ[F] L)) =
      ClassicalQuadraticNormCharacter.quadraticNormCharacter F hchar
        (Units.mk0 (Algebra.discr F b) (Algebra.discr_not_zero_of_basis F b))

end GL3LLC.ClassicalFiniteReciprocity
