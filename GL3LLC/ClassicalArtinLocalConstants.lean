import GL3LLC.FiniteGaloisRepresentations
import LanglandsFirstMainLemma.Basic.CharacterConductorExistence
import LanglandsFirstMainLemma.Delta.FiniteDefinition
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Classical Artin local constants on actual finite Galois representations

The named root number and its general laws are the finite-image form of
Langlands, On the Functional Equation of the Artin L-functions, Theorem A,
printed p. vii. The preceding rank-one definition, p. vi, uses the same
character prefactor and finite-sum normalization as FML's `deltaFinite`.
https://publications.ias.edu/sites/default/files/on-the-functional-equation-of-the-artin-l-functions_rpl_6.pdf

`reciprocityCharacter` denotes the finite reciprocity pullback compatible
with Langlands's rank-one convention. We do not identify this convention
with an independently chosen arithmetic/geometric Frobenius convention.
The rank-one law below fixes the convention used throughout.

All arguments are actual fields, characters and Mathlib FDRep objects.
No caller-supplied epsilon family, cubic induction identity, discriminant
value or manuscript Gaussian comparison is assumed.
-/

namespace GL3LLC.ClassicalArtinLocalConstants

open LanglandsFirstMainLemma FiniteGaloisRepresentations CategoryTheory

section Base

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [hLocal : IsNonarchimedeanLocalField F]
  [Algebra F L] [hFinite : Module.Finite F L] [hGalois : IsGalois F L]


/-- Langlands's finite reciprocity map: the abelianized quotient to the
finite Galois group composed with the inverse of his Weil-group transfer
isomorphism (Section 1, printed pp. 1-3). -/
axiom langlandsFiniteReciprocity
    (F L : Type) [Field F] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra F L] [Module.Finite F L] [IsGalois F L] :
    Fˣ →* Abelianization (L ≃ₐ[F] L)

/-- Classical continuity of a finite reciprocity character pullback. -/
axiom continuous_reciprocity_pullback (chi : (L ≃ₐ[F] L) →* ℂˣ) :
    Continuous ((Abelianization.lift chi).comp (langlandsFiniteReciprocity F L))

/-- The actual character pullback along the named finite reciprocity map.
Its multiplicative compatibility is proved from the quotient construction. -/
noncomputable def reciprocityCharacter :
    ((L ≃ₐ[F] L) →* ℂˣ) →* ContinuousQuasiChar F where
  toFun chi :=
    { toMonoidHom := (Abelianization.lift chi).comp (langlandsFiniteReciprocity F L)
      continuous_toFun := continuous_reciprocity_pullback F L chi }
  map_one' := by
    apply ContinuousMonoidHom.ext
    intro u
    change Abelianization.lift (1 : (L ≃ₐ[F] L) →* ℂˣ)
      (langlandsFiniteReciprocity F L u) = 1
    exact QuotientGroup.induction_on (langlandsFiniteReciprocity F L u) (fun _ => rfl)
  map_mul' := by
    intro chi eta
    apply ContinuousMonoidHom.ext
    intro u
    change Abelianization.lift (chi * eta) (langlandsFiniteReciprocity F L u) =
      Abelianization.lift chi (langlandsFiniteReciprocity F L u) *
        Abelianization.lift eta (langlandsFiniteReciprocity F L u)
    exact QuotientGroup.induction_on (langlandsFiniteReciprocity F L u) (fun _ => rfl)

/-- The classical Artin root number of an actual finite Galois
representation and a nontrivial local additive character. -/
axiom rootNumber
    (F L : Type) [Field F] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra F L] [Module.Finite F L] [IsGalois F L]
    (psi : LocalAddCharData F) (V : FDRep ℂ (L ≃ₐ[F] L)) : ℂˣ

/-- Classical isomorphism invariance. -/
axiom rootNumber_iso (psi : LocalAddCharData F)
    (V W : FDRep ℂ (L ≃ₐ[F] L)) (i : V ≅ W) :
    rootNumber F L psi V = rootNumber F L psi W

/-- Classical direct-sum multiplicativity (Langlands Theorem A(ii)). -/
axiom rootNumber_sum (psi : LocalAddCharData F)
    (V W : FDRep ℂ (L ≃ₐ[F] L)) :
    rootNumber F L psi (sumRep V W) =
      rootNumber F L psi V * rootNumber F L psi W

/-- Classical rank-one compatibility (Langlands Theorem A(i)), stated
using the existing computational finite local constant and every denominator. -/
axiom rootNumber_line (psi : LocalAddCharData F)
    (chi : (L ≃ₐ[F] L) →* ℂˣ)
    (Gamma : AdmissibleGamma F
      (canonicalLocalQuasiCharData F (reciprocityCharacter F L chi)) psi) :
    (rootNumber F L psi (lineRep chi) : ℂ) =
      deltaFinite (canonicalLocalQuasiCharData F (reciprocityCharacter F L chi)) psi Gamma

end Base

/-- Classical induction for equal dimensions (Langlands Theorem A(iii)).
The common induction factor cancels; no cubic specialization occurs. -/
axiom rootNumber_induction_equal_dim
    (F T L : Type) [Field F] [Field T] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [Algebra F T] [Algebra T L] [Algebra F L] [IsScalarTower F T L]
    [ValuativeExtension F T] [Module.Finite F T] [Algebra.IsSeparable F T]
    [Module.Finite F L] [Module.Finite T L] [IsGalois F L] [IsGalois T L]
    (psiF : LocalAddCharData F) (psiT : LocalAddCharData T)
    (htrace : ∀ x : T, psiT.character x = psiF.character (Algebra.trace F T x))
    (V W : FDRep ℂ (L ≃ₐ[T] L))
    (hdim : Module.finrank ℂ V = Module.finrank ℂ W) :
    letI := Fintype.ofFinite (L ≃ₐ[F] L)
    rootNumber F L psiF (indRep (AlgEquiv.restrictScalarsHom F) V) *
      rootNumber T L psiT W =
    rootNumber F L psiF (indRep (AlgEquiv.restrictScalarsHom F) W) *
      rootNumber T L psiT V

end GL3LLC.ClassicalArtinLocalConstants
