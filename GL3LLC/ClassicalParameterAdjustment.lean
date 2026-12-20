import GL3LLC.CubicParameter
import GL3LLC.DeepSimpleComparison

/-!
# Classical change of simple-character parameter

* Bushnell–Henniart, Explicit local Jacquet–Langlands correspondence:
  the non-dyadic wild case, §1.1 (the unique field-pure order),
  §2.1 Definition and Proposition (2), pp. 5 and 11 of the preprint
  https://arxiv.org/pdf/1709.09609.
* Bushnell–Henniart, Local Langlands correspondence and ramification
  for Carayol representations, §§6.1–6.2 Propositions, (10.1.1),
  (10.6.1) and §10.6 Lemma 1, pp. 64, 97 and 105 of the preprint
  https://arxiv.org/pdf/1611.09258.

Both statements below are restricted to minimal cubics. We use the
regular basis for each field, so the unchanged simple character is
expressed by Same. The field-pure order is unique. Passing between these
two bases therefore preserves the powers of its radical. For the deep
statement we use §6.2 only where m > 2w, so the new field is separable
with the same wild different and the integer in (10.1.1) is m-w.
Neither statement mentions an inducing line, a representation, or a
local factor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic CubicMinimalGenerator CubicIwahoriBasis GodementJacquet
open Section17IwahoriPowers

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)

/-- Minimality and purity conditions used by both adjustments. -/
def Minimal : Prop :=
  Algebra.adjoin F ({A.β} : Set A.E) = ⊤ ∧ m.Coprime (ramificationIndex F A.E) ∧
  (∃ (ϖ : F) (hϖ : (ValuativeRel.valuation F).IsUniformizer ϖ),
    let u := normalized F A.E A.degree A.res m A.β A.order ϖ hϖ
    residueMap A.E u ≠ 0 ∧
    Algebra.adjoin (ResidueField F) ({residueMap A.E u} : Set (ResidueField A.E)) = ⊤) ∧
  ∀ (t : A.Eˣ) (r : ℤ) (X : Mat F), InIwahoriPower F r X →
    InIwahoriPower F r ((A.unitEmb t).val * X * ((A.unitEmb t)⁻¹).val)

theorem minimal (hp : ¬ 3 ∣ m) : A.Minimal := by
  let ϖ : F := integralNorm F A.E A.pi
  have hϖ : (ValuativeRel.valuation F).IsUniformizer ϖ := by
    unfold ϖ
    rw [coe_integralNorm]
    exact CubicNormResidue.norm_uniformizer F A.E A.res _ A.uniformizer
  exact ⟨adjoin_eq_top F A.E A.degree A.res m hp A.β A.order,
    coprime_ramificationIndex F A.E A.degree A.res m hp,
    ⟨ϖ, hϖ, residue_ne_zero F A.E A.degree A.res m A.β A.order ϖ hϖ,
      residue_adjoin_eq_top F A.E A.degree A.res m A.β A.order ϖ hϖ⟩,
    embUnit_conj_layer F A.E A.degree A.res A.pi A.uniformizer⟩

namespace ClassicalAdjustment

/-- BH19Char §2.1, Proposition (2), in the one-jump case. -/
axiom adapted (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (hmin : A.Minimal) (hs : A.IsSimple ψ) :
    ∃ D : CubicParameter F m, A.Same D ∧ D.IsAdapted ψ

/-- BH19Car §10.6 Lemma 1 with §§6.1–6.2. -/
axiom quadratic [Algebra.IsSeparable F A.E]
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (hmin : A.Minimal) (hs : A.IsSimple ψ)
    (w : ℕ) (hdiff : A.HasDifferent w) (hlarge : 2*w < m) :
    ∃ D : CubicParameter F m, A.Same D ∧ Algebra.IsSeparable F D.E ∧
      D.HasDifferent w ∧ D.IsSimple ψ ∧ D.Quadratic ψ ((m+1-w)/2)

end ClassicalAdjustment

end GL3LLC.CubicParameter
