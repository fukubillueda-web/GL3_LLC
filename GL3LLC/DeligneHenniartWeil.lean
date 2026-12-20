import GL3LLC.WeilCosetTensor
import GL3LLC.WeilPermutationBound
import GL3LLC.CyclicHighInduction
import GL3LLC.CyclicWeilSign

/-!
# Classical inputs for variation and vector induction

Deligne and Henniart, Sur la variation, par torsion, des constantes
locales d'équations fonctionnelles de fonctions L, Inventiones 64 (1981),
§§0.5–0.7 (pp. 92–93), Theorems 4.2(i), 4.6 and Lemmas 4.3, 4.7
(pp. 108–110). https://publications.ias.edu/sites/default/files/Number43.pdf

We use the virtual dimension-zero formulas for an actual irreducible
representation or permutation representation minus its dimension times
the trivial representation. At arbitrary s the wild factor carries the
unramified twist by the absolute value to the power s−1/2, which has
no effect on its restriction to inertia or the indicated coefficients.
The weight-zero ratios are independent of the measure. The permutation
action is the action on field embeddings, as in DH81 §0.6.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open LocalWeil MonomialInduction CubicInductionConstant ArtinTraceCharacter
open scoped Classical LocalWeil

namespace DeligneHenniart

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Theorem 4.2(i) and Lemma 4.3. For the virtual representation
V − dim V the upper bound is Sw(V)/dim V by §0.6. For the wild line
the break is d by §0.7. The determinant is evaluated at a lift of the
linearization coefficient. The congruence is modulo p-power roots. -/
axiom congruence_irreducible (ψ : LocalAddCharData F) (V : FDRep ℂ (W F))
    (hs : smooth F V) (hi : Irreducible F V)
    (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hdpos : 0 < d)
    (hgap : swan F V < d * Module.finrank ℂ V)
    (g : W F) (hc : ∀ u : Fˣ, u ∈ unitFiltration F d →
      ν.character u = ψ.character ((recMap F g : F)*((u:F) - 1)))
    (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    ∃ k : ℕ, (epsilon F (twist V (lift F ν.character)) ψ s *
      (determinantCharacter V g : ℂ) / lineEpsilon F ν ψ Γ s ^ Module.finrank ℂ V) ^
        (residueCharacteristic F ^ k) = 1

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T]

/-- Theorem 4.6 and Lemma 4.7 with wild line ν and virtual representation
P − [T:F], for P the permutation action of W_F on the embeddings of T.
The hypothesis on the truncated exponential is explicit. -/
axiom permutation_line (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F) (ν : LocalQuasiCharData F) (d : ℕ)
    (hd : ν.conductor = d+1) (b : ℕ) (hb : PermutationBound F T b) (hgap : 2*b < d)
    (g : W F) (hE : ∀ u : Fˣ, ∀ x : F, x ∈ lattice F ((d/2+1:ℕ):ℤ) →
      (u:F) = 1 + x + x^2/2 → ν.character u = ψ.character ((recMap F g:F) * x))
    (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (twist (induced F T 1) (lift F ν.character)) ψ s =
      (determinantCharacter (induced F T 1) g : ℂ)⁻¹ *
        lineEpsilon F ν ψ Γ s ^ Module.finrank F T

/-- Theorem 4.6 with virtual representation P − [T:F] tame, so its
break bound is zero. We only require a lift of the class at which
its determinant is evaluated. -/
axiom tame_tensor (ψ : LocalAddCharData F)
    (V : FDRep ℂ (W F)) (hs : smooth F V) (hpos : 0 < Module.finrank ℂ V)
    (hw : ∀ v : V, (∀ g ∈ wildInertia F, V.ρ g.val v = v) → v = 0)
    (ht : ∀ g ∈ wildInertia F, ∀ y : Points F T, g.val • y = y) (s : ℂ) :
    ∃ g : W F, epsilon F (permutationTensor F T V) ψ s =
      (determinantCharacter (induced F T 1) g : ℂ) *
        epsilon F V ψ s ^ Module.finrank F T

end DeligneHenniart

namespace LocalWeil

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [Algebra.IsSeparable F T]

/-- Langlands, On the Functional Equation of the Artin L-functions,
Theorem A (i),(iii), p. vii. The common scalar in the line and vector
formulations is left unspecified. The trace character is used on T.
https://publications.ias.edu/sites/default/files/on-the-functional-equation-of-the-artin-l-functions_rpl_6.pdf -/
axiom vector_induction (ψ : LocalAddCharData F) :
    ∃ c : ℂˣ,
      (∀ (U : FDRep ℂ (W T)), smooth T U → ∀ s : ℂ,
        epsilon F (vectorInduced F T U) ψ s =
          (c:ℂ) ^ Module.finrank ℂ U * epsilon T U (traceAddCharData F T ψ) s) ∧
      ∀ (χ : LocalQuasiCharData T) (Γ : AdmissibleGamma T χ (traceAddCharData F T ψ))
        (s : ℂ), epsilon F (induced F T χ.character) ψ s =
          (c:ℂ) * lineEpsilon T χ (traceAddCharData F T ψ) Γ s

/-- Identify the constant by the trivial line, in the same normalization
as the explicit cubic induction calculations. -/
theorem epsilon_vector_induced (ψ : LocalAddCharData F) (U : FDRep ℂ (W T))
    (hU : smooth T U) (s : ℂ) :
    epsilon F (vectorInduced F T U) ψ s =
      (langlandsConstant F T ψ : ℂ) ^ Module.finrank ℂ U *
        epsilon T U (traceAddCharData F T ψ) s := by
  obtain ⟨c,h,hc⟩ := vector_induction F T ψ
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := T)
    (χ := trivialQuasiCharData T) (ψ := traceAddCharData F T ψ)
  have he := hc (trivialQuasiCharData T) Γ (1/2)
  rw [epsilon_half, lineEpsilon_one_half, mul_one] at he
  change (central F (induced F T 1) ψ : ℂ) = (c:ℂ) at he
  rw [central_induced_one] at he
  rw [h U hU, he]

end LocalWeil

end GL3LLC
