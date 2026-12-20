import LanglandsFirstMainLemma.Lamprecht.Formula

/-!
# The classical quadratic norm-residue character

The external input is the quadratic specialization of local reciprocity and
its tame symbol formula: R. Sharifi, Algebraic Number Theory, Chapter 9,
Definition 9.3.2, Proposition 9.3.4(a,b), and Theorem 9.3.8,
https://www.math.ucla.edu/~sharifi/notes/algnum-ch09.html .
The displayed tame symbol is
`((-1)^(v(a)*v(b))*a^v(b)/b^v(a))^((q-1)/2)` in the residue field.
For quadratic values, inversion has no effect, giving the formula below.

The character is fixed by its actual norm equation `b=x^2-a*y^2` and its
order-two condition. No cubic discriminant, induction constant, or Gaussian
comparison is an external input here.
-/

namespace GL3LLC.ClassicalQuadraticNormCharacter

open LanglandsFirstMainLemma

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An integral unit regarded as a field unit. -/
noncomputable def integralUnit (u : (ringOfIntegers F)ˣ) : Fˣ :=
  Units.map (ringOfIntegers F).subtype.toMonoidHom u

/-- The defining norm condition, quadratic order, and the classical tame
symbol formula for arbitrary integer valuations. -/
def IsQuadraticNormCharacter (a : Fˣ) (chi : ContinuousQuasiChar F) : Prop :=
  (∀ b : Fˣ, chi b ^ 2 = 1) ∧
  (∀ b : Fˣ, chi b = 1 ↔ ∃ x y : F, (b : F) = x ^ 2 - (a : F) * y ^ 2) ∧
  (∀ (pi : Fˣ), (ValuativeRel.valuation F).IsUniformizer (pi : F) →
    ∀ (u v : (ringOfIntegers F)ˣ) (r s : ℤ),
    a = integralUnit F u * pi ^ r →
    letI := residueFieldFintype F
    (chi (integralUnit F v * pi ^ s) : ℂ) =
      finiteQuadraticChar (ResidueField F) (-1) ^ (r * s) *
      finiteQuadraticChar (ResidueField F) (residueMap F (u : ringOfIntegers F)) ^ s *
      finiteQuadraticChar (ResidueField F) (residueMap F (v : ringOfIntegers F)) ^ r)

/-- **Classical external input.** Local reciprocity's quadratic norm
character and the tame symbol formula, in odd residue characteristic. -/
axiom exists_quadraticNormCharacter
    (hchar : ringChar (ResidueField F) ≠ 2) (a : Fˣ) :
    ∃ chi : ContinuousQuasiChar F, IsQuadraticNormCharacter F a chi

/-- The actual quadratic norm character selected by the classical theorem. -/
noncomputable def quadraticNormCharacter
    (hchar : ringChar (ResidueField F) ≠ 2) (a : Fˣ) : ContinuousQuasiChar F :=
  Classical.choose (exists_quadraticNormCharacter F hchar a)

theorem quadraticNormCharacter_spec
    (hchar : ringChar (ResidueField F) ≠ 2) (a : Fˣ) :
    IsQuadraticNormCharacter F a (quadraticNormCharacter F hchar a) :=
  Classical.choose_spec (exists_quadraticNormCharacter F hchar a)

theorem quadraticNormCharacter_sq
    (hchar : ringChar (ResidueField F) ≠ 2) (a b : Fˣ) :
    quadraticNormCharacter F hchar a b ^ 2 = 1 :=
  (quadraticNormCharacter_spec F hchar a).1 b

theorem quadraticNormCharacter_norm_iff
    (hchar : ringChar (ResidueField F) ≠ 2) (a b : Fˣ) :
    quadraticNormCharacter F hchar a b = 1 ↔
      ∃ x y : F, (b : F) = x ^ 2 - (a : F) * y ^ 2 :=
  (quadraticNormCharacter_spec F hchar a).2.1 b

theorem quadraticNormCharacter_tame
    (hchar : ringChar (ResidueField F) ≠ 2) (a pi : Fˣ)
    (hpi : (ValuativeRel.valuation F).IsUniformizer (pi : F))
    (u v : (ringOfIntegers F)ˣ) (r s : ℤ)
    (ha : a = integralUnit F u * pi ^ r) :
    letI := residueFieldFintype F
    (quadraticNormCharacter F hchar a (integralUnit F v * pi ^ s) : ℂ) =
      finiteQuadraticChar (ResidueField F) (-1) ^ (r * s) *
      finiteQuadraticChar (ResidueField F) (residueMap F (u : ringOfIntegers F)) ^ s *
      finiteQuadraticChar (ResidueField F) (residueMap F (v : ringOfIntegers F)) ^ r :=
  (quadraticNormCharacter_spec F hchar a).2.2 pi hpi u v r s ha

end GL3LLC.ClassicalQuadraticNormCharacter
