import GL3LLC.BoundaryConceptualFactor
import GL3LLC.WeilProjectiveRigidity
import GL3LLC.WeilTameExtension

/-!
# Classical refined Swan inputs in rank three

Bushnell and Henniart, Local tame lifting for GL(n) II, Astérisque 254
(1999), §1.4 p. 16 and Chapter 2, §§2.1–2.2 pp. 21–22, Lemma 2.5
p. 27. https://www.numdam.org/issue/AST_1999__254__R3_0.pdf

We use their statements only at p = 3 and m = 1 in their notation,
so the dimension is 3. The hypotheses in §2.2 require irreducibility
on wild inertia. Reciprocity sends geometric Frobenius to a uniformizer
and the measure is self-dual. The character has conductor the maximal
ideal. Lemma 2.5(i),(iii) records Deligne–Henniart (1981), [13] there,
and its tame restriction consequence. Part (ii) is the formula of
Henniart (1984), [19] there. The fractional power is made explicit by
a choice of a cube root. Changing this choice contributes a cube root
of unity, which is already in the modulus.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open MonomialInduction CubicInductionConstant ArtinTraceCharacter

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A representative of the inverse refined Swan class, with the
reciprocity convention of the manuscript. -/
def InverseClass (V : FDRep ℂ (W F)) (ψ : LocalAddCharData F) (a : Fˣ) : Prop :=
  ∀ η : ContinuousQuasiChar F, (∀ u ∈ unitFiltration F 1, η u = 1) →
    ∀ s : ℂ, epsilon F (twist V (lift F η)) ψ s =
      (η a : ℂ)⁻¹ * epsilon F V ψ s

namespace ClassicalRefinement

/-- Deligne–Henniart, in the form of Bushnell–Henniart Lemma 2.5(i). -/
axiom exists_class (hchar : residueCharacteristic F = 3) (V : FDRep ℂ (W F))
  (hs : smooth F V) (hi : Irreducible F V) (hw : irreducibleOnWildInertia F V)
  (hd : Module.finrank ℂ V = 3) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    : ∃ a : Fˣ, InverseClass F V ψ a ∧
    ∀ b : Fˣ, InverseClass F V ψ b → b / a ∈ unitFiltration F 1

/-- Tame restriction in Bushnell–Henniart Lemma 2.5(iii), with extension
degree prime to three. -/
axiom restrict_class (hchar : residueCharacteristic F = 3) (V : FDRep ℂ (W F))
  (hs : smooth F V) (hi : Irreducible F V) (hw : irreducibleOnWildInertia F V)
  (hd : Module.finrank ℂ V = 3) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
    [Module.Finite F T] [Algebra.IsSeparable F T] (ht : ¬ 3 ∣ Module.finrank F T)
    (a : Fˣ) (ha : InverseClass F V ψ a) :
    InverseClass T (restrict F T V) (traceAddCharData F T ψ)
      (Units.map (algebraMap F T).toMonoidHom a)

/-- Henniart, Inventiones 78 (1984), §5, Corollary 2 and Remark 4,
as stated in Bushnell–Henniart Lemma 2.5(ii). The Gaussian in §1.4
uses one half of the quadratic coefficient. -/
axiom congruence (hchar : residueCharacteristic F = 3) (V : FDRep ℂ (W F))
  (hs : smooth F V) (hi : Irreducible F V) (hw : irreducibleOnWildInertia F V)
  (hd : Module.finrank ℂ V = 3) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (a : Fˣ) (ha : InverseClass F V ψ a)
    (S : ℕ) (ho : ord F (a:F) = ((-(S:ℤ)):WithTop ℤ))
    (π : ringOfIntegers F) (hπ : (ValuativeRel.valuation F).IsUniformizer (π:F))
    (t : W F) (ht : recMap F t = a) :
    letI := residueFieldFintype F
    let G := if Even S then
      (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ * ∑ z : ResidueField F,
        (ψ.character ((a:F) * (π:F)^S * (teichmuller F z : F)^2 / 2) : ℂ)
      else 1
    ∃ w : ℂ, w^3 = (determinantCharacter V t : ℂ)⁻¹ ∧
      ∃ k : ℕ, ((central F V ψ : ℂ) / (w * G^3)) ^ (3^k : ℕ) = 1

end ClassicalRefinement
end GL3LLC.LocalWeil
