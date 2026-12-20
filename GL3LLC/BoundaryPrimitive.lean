import GL3LLC.SelfTwistDiagonal
import GL3LLC.BoundaryProjectiveTwist
import GL3LLC.BoundaryNoStableLine
import GL3LLC.WeilRestrictionTwist

/-!
# Primitivity for the degree-four boundary splitting field

In `rem:boundary-primitivity`, three permuted lines would give a nontrivial
self-twist whose conjugates belong to the same order-three subgroup.
Its digit would span a Galois-stable line on the octic plane.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryPrimitive

open CategoryTheory LocalWeil BoundaryCharacterAction BoundaryOcticPlane
open BoundaryTameSplittingCompletion2 BoundaryProjectiveTwist BoundaryNoStableLine

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]
  [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  [Polynomial.IsSplittingField F T (integralBoundaryOctic s N)]
  (b : ℕ) (hb : ramificationIndex F T * m = 4*b) (hb₀ : 0 < b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (φ : LocalAddCharData T) (hφ : φ.conductor = -1)
  (τ : FDRep ℂ (W T)) (hsmooth : smooth T τ)
  (hd : Module.finrank ℂ τ = 3) (hn : Nat.card (SelfTwist.X τ) = 9)
  (hdigits : BoundaryTwistDigits.Realizes T b φ ϖ (selfTwists T τ)
    (scaledS F T m N s hN hs ((ϖ:T)^b) (BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ))
    (scaledB F T m N s hN hs ((ϖ:T)^b) (BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ)))
  (hφg : ∀ g : T ≃ₐ[F] T, ∀ x : T, φ.character (g x) = φ.character x)
  (hx : ∀ g : T ≃ₐ[F] T, ∀ η ∈ selfTwists T τ, pull g η ∈ selfTwists T τ)
  (hdeg : Module.finrank F T = 4)

local notation "ℓ" => (ϖ:T)^b
local notation "H₀" => BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ

include hb₀ hφ hsmooth hd hn hdigits hφg hx hdeg in
/-- An extension of the matched representation from the quartic splitting
field admits no system of three permuted lines. -/
theorem primitive (R : FDRep ℂ (W F)) (i : Nonempty (LocalWeil.restrict F T R ≅ τ)) :
    ¬ SelfTwist.PermutedLines R := by
  intro hperm
  obtain ⟨χ, hχ, hconj⟩ := SelfTwist.invariant_line_of_permuted R (inclusion F T) τ i hn
    (conjugation F T) (inclusion_conjugation F T) hperm
  obtain ⟨e, he⟩ := hdigits
  let j := selfTwistsEquiv T τ hsmooth hd
  let v := (e (j.symm χ)).toAdd
  have hv : v ≠ 0 := by
    intro hz
    apply hχ
    apply j.symm.injective
    apply e.injective
    rw [map_one, map_one]
    exact congrArg Multiplicative.ofAdd hz
  apply plane_no_stable_line F T m N s hN hs ℓ H₀ hdeg v hv
  intro g
  obtain ⟨t, ht⟩ := projection_surjective F T (galoisEmbedding F T) g.symm
  let d := relabel F T τ hsmooth hd hx g.symm
  have hdχ : (d χ).val = χ.val.comp (conjugation F T t).toMonoidHom := by
    apply MonoidHom.ext
    intro w
    unfold d
    rw [← ht]
    exact relabel_conjugation F T τ hsmooth hd hx t χ w
  have hact : (e (j.symm (d χ))).toAdd = planeAction F T m N s hN hs ℓ H₀ g v :=
    digit_equivariant F T m N s hN hs b hb₀ ϖ hϖ H₀ φ hφ g.symm (hφg g.symm)
      (selfTwists T τ) e he (j.symm χ) (j.symm (d χ))
      (relabel_pull F T τ hsmooth hd hx g.symm χ)
  rw [← hact]
  rcases hconj t with h | h
  · left
    rw [show d χ = χ from Subtype.ext (hdχ.trans h)]
  · right
    rw [show d χ = χ⁻¹ from Subtype.ext (hdχ.trans h), map_inv, map_inv]
    rfl

end GL3LLC.BoundaryPrimitive
