import GL3LLC.IwahoriFourier
import GL3LLC.Section17ClassicalDepth
import GL3LLC.EpsilonPower

/-!
# The classical Godement–Jacquet functional equation on determinant shells

The equation below is restricted to Schwartz functions for which both
integrands are integrable and each is supported at one determinant order.
On those supports the two powers of the absolute determinant are constant.
This avoids giving a meaning to divergent integrals at arbitrary s.

* Godement–Jacquet, Zeta Functions of Simple Algebras, Theorem 3.3,
  in the form of Jiang–Luo, Certain Fourier Operators and their Associated
  Poisson Summation Formulae on GL1, §2.2, (2.7)–(2.9) and Theorem 2.4(3),
  pp. 9–10. We use the positive trace pairing in (2.7).
  https://arxiv.org/pdf/2108.03566
* Goldfeld–Jacquet, Automorphic representations and L-functions for GL(n),
  §2.2 Theorem 2.1 and §2.3 p. 8, supercuspidal case. Both L-factors are
  one in rank greater than one. Their negative Fourier pairing corresponds
  to replacing their additive character by its inverse.
  https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf
* Bushnell–Henniart, Langlands parameters for epipelagic representations
  of GL_n, §1.2, p. 3, for the Swan exponent when ψ has conductor −1 in
  the FML convention. https://arxiv.org/pdf/1302.4304

The GJ integrals here use the same Haar measure on GL₃. The additive
measure satisfies self-duality for the specified character. No test
function, volume, matrix coefficient or twist evaluation is an input.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.GodementJacquet

open Section17Supercuspidal Section17ClassicalDepth Section17IwahoriFixedVector
open EpsilonPower

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The nonzero central value of the standard Godement–Jacquet epsilon
factor. We use the value only on smooth irreducible cuspidal representations. -/
axiom central (ρ : Representation ℂ (Group3 F) V) (ψ : LocalAddCharData F) : ℂˣ

/-- The standard factor with the conductor convention of the manuscript
for a character of conductor ideal the maximal ideal. -/
def epsilon (ρ : Representation ℂ (Group3 F) V) (ψ : LocalAddCharData F) (s : ℂ) : ℂ :=
  (central F ρ ψ : ℂ) * power F (swanConductor F ρ : ℤ) s

/-- A matrix coefficient using a vector and a smooth dual vector. -/
def IsCoefficient (ρ : Representation ℂ (Group3 F) V) (f : Group3 F → ℂ) : Prop :=
  ∃ (v : V) (l : Module.Dual ℂ V), (∀ g, f g = l (ρ g v)) ∧
    ∃ K : Subgroup (Group3 F), IsOpen (K : Set (Group3 F)) ∧
      ∀ g ∈ K, ∀ w, l (ρ g w) = l w

/-- A shell indexed by the logarithm to base q of the absolute determinant. -/
def OnShell (f : Group3 F → ℂ) (a : ℤ) : Prop :=
  ∀ g, f g ≠ 0 → ord F (g.val.det) = ((-a : ℤ) : WithTop ℤ)

def twist (ρ : Representation ℂ (Group3 F) V) (ν : ContinuousQuasiChar F) :
    Representation ℂ (Group3 F) V :=
  inverseDeterminantTwist ρ ν⁻¹

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem twist_apply (ρ : Representation ℂ (Group3 F) V) (ν : ContinuousQuasiChar F)
    (g : Group3 F) (v : V) :
    twist F ρ ν g v = (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • ρ g v := by
  simp [twist]

theorem supercuspidal_twist (ρ : Representation ℂ (Group3 F) V)
    (hρ : IsSupercuspidal ρ) (ν : LocalQuasiCharData F) :
    IsSupercuspidal (twist F ρ ν.character) := by
  apply hρ.inverseDeterminantTwist_of_trivial ν.character⁻¹ ν.conductor
  intro u hu
  simp [ν.isConductor.trivial u hu]

/-- GJ Theorem 3.3, with n = 3. The first shell contributes
q^(a(s+1)), the dual one q^(b(2−s)). -/
axiom functional_equation [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
    [MeasurableSpace (Group3 F)] [BorelSpace (Group3 F)]
    (ρ : Representation ℂ (Group3 F) V)
    (hρ : IsSupercuspidal ρ) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    ∃ (μ : Measure (Mat F)) (dg : Measure (Group3 F)),
      μ.IsAddHaarMeasure ∧ dg.IsHaarMeasure ∧ SelfDual F ψ μ ∧
      ∀ (Φ : Mat F → ℂ) (f : Group3 F → ℂ),
        Schwartz F Φ → IsCoefficient F ρ f →
        let Z := fun g : Group3 F => Φ g.val * f g
        let Z' := fun g : Group3 F => fourier F ψ μ Φ g.val * f g⁻¹
        ∀ a b : ℤ, OnShell F Z a → OnShell F Z' b →
          Integrable Z dg → Integrable Z' dg → ∀ s : ℂ,
          (∫ g, Z' g ∂dg) * (residueCard F : ℂ) ^ ((b : ℂ) * (2 - s)) =
            epsilon F ρ ψ s * ((∫ g, Z g ∂dg) *
              (residueCard F : ℂ) ^ ((a : ℂ) * (s + 1)))

end
end GL3LLC.GodementJacquet
