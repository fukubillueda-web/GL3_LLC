import GL3LLC.LocalWeilSmooth
import GL3LLC.EpsilonPower

/-!
# Classical Weil local factors

We use the rank-one formula on the given continuous character, and the
coset-basis induction on the actual Weil group. The only induction law
here is Langlands's law for every finite separable extension and every
line. Its proportionality factor is unspecified. The comparison with the
finite Galois realization of lambda is proved separately.

Langlands, On the Functional Equation of the Artin L-functions,
pp. vi–vii, Theorem A (i),(iii), §1 and §2. The unramified parameter is
the twist by the power s-1/2 of the absolute value. Norm compatibility
makes the same parameter occur over E. Equivalence of representations,
including passage through finite Galois quotients, preserves the constant.
https://publications.ias.edu/sites/default/files/on-the-functional-equation-of-the-artin-l-functions_rpl_6.pdf

Tate, Number theoretic background, §§3.2.6, 3.4.5, 3.6, in particular
(3.6.5), p. 17, gives the power of q for the Langlands normalization.
We use Tate's n(psi), equal to the FML conductor, the negative of the
ideal exponent c(psi) used by the manuscript.
https://ncatlab.org/nlab/files/TateNumberTheory.pdf
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory EpsilonPower ArtinTraceCharacter
open ClassicalArtinLocalConstants FiniteGaloisRepresentations

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The classical Artin conductor exponent (Tate §3.4). As with the
central value, only the values on smooth representations are used. -/
axiom artinConductor (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (V : FDRep ℂ (W F)) : ℕ

/-- Langlands's nonzero constant at 1/2 with the self-dual measure.
Values outside the smooth category are unspecified. -/
axiom central (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (V : FDRep ℂ (W F)) (ψ : LocalAddCharData F) : ℂˣ

/-- Tate's formula (3.6.5) with the shift s-1/2. -/
def epsilon (V : FDRep ℂ (W F)) (ψ : LocalAddCharData F) (s : ℂ) : ℂ :=
  (central F V ψ : ℂ) * power F ((artinConductor F V : ℤ) +
    (Module.finrank ℂ V : ℤ) * ψ.conductor) s

theorem epsilon_half (V : FDRep ℂ (W F)) (ψ : LocalAddCharData F) :
    epsilon F V ψ (1 / 2) = (central F V ψ : ℂ) := by
  rw [epsilon, power_half, mul_one]

/-- Computational rank-one factor in the same normalization, with
an arbitrary permitted finite-sum denominator. -/
def lineEpsilon (χ : LocalQuasiCharData F) (ψ : LocalAddCharData F)
    (Γ : AdmissibleGamma F χ ψ) (s : ℂ) : ℂ :=
  deltaFinite χ ψ Γ * power F ((χ.conductor : ℤ) + ψ.conductor) s

theorem lineEpsilon_independent (χ : LocalQuasiCharData F) (ψ : LocalAddCharData F)
    (Γ Γ' : AdmissibleGamma F χ ψ) (s : ℂ) :
    lineEpsilon F χ ψ Γ s = lineEpsilon F χ ψ Γ' s := by
  rw [lineEpsilon, lineEpsilon, deltaFinite_gamma_independent χ ψ Γ' Γ]

theorem lineEpsilon_half (χ : LocalQuasiCharData F) (ψ : LocalAddCharData F)
    (Γ : AdmissibleGamma F χ ψ) :
    lineEpsilon F χ ψ Γ (1 / 2) = deltaFinite χ ψ Γ := by
  rw [lineEpsilon, power_half, mul_one]

theorem lineEpsilon_one_half (ψ : LocalAddCharData F)
    (Γ : AdmissibleGamma F (trivialQuasiCharData F) ψ) :
    lineEpsilon F (trivialQuasiCharData F) ψ Γ (1 / 2) = 1 := by
  rw [lineEpsilon_half, deltaFinite_conductor_zero F _ rfl ψ Γ]
  rfl

/-- Langlands Theorem A assigns factors to equivalence classes. -/
axiom epsilon_iso (V V' : FDRep ℂ (W F)) (h : smooth F V) (h' : smooth F V')
    (i : V ≅ V') (ψ : LocalAddCharData F) (s : ℂ) :
    epsilon F V ψ s = epsilon F V' ψ s

/-- Compatibility with the already named finite Galois root number.
The restriction is along the actual map induced by j. -/
axiom central_finite
    (L : Type) [Field L] [Algebra F L] [Module.Finite F L] [IsGalois F L]
    (j : L →ₐ[F] AlgebraicClosure F) (V : FDRep ℂ (L ≃ₐ[F] L))
    (ψ : LocalAddCharData F) :
    central F (resRep (projection F L j) V) ψ = rootNumber F L ψ V

/-- Langlands's general induction law for one-dimensional inducing
representations. The finite sum is the character formula on p. vi.
There is one constant for all characters and all values of s. -/
axiom line_induction
    (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
    (ψ : LocalAddCharData F) :
    ∃ c : ℂˣ, ∀ (χ : LocalQuasiCharData E)
      (Γ : AdmissibleGamma E χ (traceAddCharData F E ψ)) (s : ℂ),
      epsilon F (induced F E χ.character) ψ s =
        (c : ℂ) * lineEpsilon E χ (traceAddCharData F E ψ) Γ s

end
end GL3LLC.LocalWeil
