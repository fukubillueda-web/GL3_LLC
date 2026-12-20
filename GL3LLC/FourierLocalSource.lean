import GL3LLC.FourierComponentChart
import GL3LLC.FourierKummerGenerator
import GL3LLC.FourierTameNormalization

/-!
# Local Fourier integrands on a cyclic source cover

With y the original coordinate, write the source curve as vⁿ = T(y)
and use the Fourier coordinate v B(y). A Laurent presentation at y = 0
specifies the whole completed field and the signed monomial in a
uniformizer. The target may separately have undergone a power change.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier Polynomial
namespace GL3LLC.Fourier.Component
open LocalWeil WittPolar LaurentEmbedding TamePower Quartic CategoryTheory
noncomputable section

variable {k : Type} [Field k]

/-- Keep denominators to specify the open where the formula is used. -/
structure Formula (k : Type) [Field k] where
  num : k[X]
  den : k[X]

namespace Formula

variable {E : Type} [Field E] (f : Formula k) (i : k →+* E) (y : E)

def regular := f.den.eval₂ i y ≠ 0
def value := f.num.eval₂ i y / f.den.eval₂ i y

def origin := f.value HahnSeries.C (parameterUnit k : k⸨X⸩)
def defined := f.regular HahnSeries.C (parameterUnit k : k⸨X⸩)

end Formula

structure Cover (k : Type) [Field k] where
  n : ℕ
  T : Formula k
  B : Formula k
  f : Formula k
  level : ℕ

namespace Cover

variable (S : Cover k)

def defined : Prop :=
  0 < S.n ∧ ¬3 ∣ S.n ∧ 0 < S.level ∧ ¬3 ∣ S.level ∧
    S.T.defined ∧ S.B.defined ∧ S.f.defined ∧ S.T.origin ≠ 0

def regular {E : Type} [Field E] (i : k →+* E) (y v : E) : Prop :=
  y ≠ 0 ∧ S.T.regular i y ∧ S.B.regular i y ∧ S.f.regular i y ∧
    v ≠ 0 ∧ v ^ S.n = S.T.value i y ∧ S.B.value i y ≠ 0

def phase {E : Type} [Field E] (i : k →+* E) (π y v : E) : E :=
  S.f.value i y + v * S.B.value i y / π ^ S.level

variable [Finite k] [CharP k 3]

def line (τ : ContinuousQuasiChar k⸨X⸩) := τ * asChar k S.f.origin

/-- The Fourier representation at the target π. The two alternatives
are the trivial source cover with power base change, and a finite
source cover without target base change. In each case we record both
the Laurent coordinate and the full inducing character. -/
def presents (τ : ContinuousQuasiChar k⸨X⸩) (R : FDRep ℂ (W k⸨X⸩)) : Prop :=
  S.defined ∧ QuasiCharTrivialOnUnitFiltration _ τ 1 ∧
  ∃ (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ),
    (S.n = 1 ∧ S.T.origin = 1 ∧ S.B.origin = criticalB m c ∧
      ∃ (a : ℕ) (_ : S.level = a) (ha : 0 < a) (hm : a ≡ 1 [MOD 3])
        (h : sw (S.line τ) = m),
        letI := separable_of_modEq k a ha hm
        R = restrict k⸨X⸩ (FieldExt k a ha) (raw m hp c _ h)) ∨
    (S.level = 1 ∧
      ∃ (U : k⸨X⸩) (hU : 0 < U.order) (V : k⸨X⸩),
        U.order = ↑S.n ∧ embed U hU S.T.origin = V ^ S.n ∧
        minpoly k⸨X⸩ (Extension.identify U hU V) = Polynomial.X ^ S.n - Polynomial.C S.T.origin ∧
        IntermediateField.adjoin k⸨X⸩ ({Extension.identify U hU V} : Set (Extension U hU)) = ⊤ ∧
        V * embed U hU S.B.origin = criticalB m c ∧
        ∃ h : sw (normLine U hU (S.line τ)) = m,
          R = raw m hp c _ h)

end Cover

end
end GL3LLC.Fourier.Component
