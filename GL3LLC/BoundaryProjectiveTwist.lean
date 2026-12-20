import GL3LLC.BoundaryTameBase
import GL3LLC.BoundaryPairingTransport
import GL3LLC.BoundaryCharacterAction
import GL3LLC.BoundaryOcticPairing
import GL3LLC.SelfTwistProjective

/-!
# Galois conjugation and the self-twist pairing

For `lem:linear-Galois-invariance`, precomposition on quasi-characters
corresponds to the inverse Galois action on the leading octic plane.
Its determinant is one, so it preserves the commutator pairing. This
gives a character twist relating each conjugate to the original Weil
representation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryProjectiveTwist

open CategoryTheory LocalWeil FiniteGaloisRepresentations MonomialInduction
open BoundaryCharacterAction BoundaryOcticPlane BoundaryTameSplittingCompletion2

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]

section Action

variable (τ : FDRep ℂ (W T)) (hsmooth : smooth T τ) (hd : Module.finrank ℂ τ = 3)
  (hx : ∀ g : T ≃ₐ[F] T, ∀ η ∈ selfTwists T τ, pull g η ∈ selfTwists T τ)

private noncomputable def pullSelfTwists (g : T ≃ₐ[F] T) :
    selfTwists T τ ≃* selfTwists T τ where
  toFun η := ⟨pull g η.val, hx g η.val η.property⟩
  invFun η := ⟨pull g.symm η.val, hx g.symm η.val η.property⟩
  left_inv η := Subtype.ext ((pull g).symm_apply_apply η.val)
  right_inv η := Subtype.ext ((pull g).apply_symm_apply η.val)
  map_mul' χ η := Subtype.ext (map_mul (pull g) χ.val η.val)

local notation "E" => selfTwistsEquiv T τ hsmooth hd

/-- Relabel the abstract Weil self-twists by pullback on the field. -/
noncomputable def relabel (g : T ≃ₐ[F] T) : SelfTwist.X τ ≃* SelfTwist.X τ :=
  ((E).symm.trans (pullSelfTwists F T τ hx g)).trans E

theorem relabel_pull (g : T ≃ₐ[F] T) (χ : SelfTwist.X τ) :
    ((E).symm (relabel F T τ hsmooth hd hx g χ)).val = pull g ((E).symm χ).val := by
  rw [relabel, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

/-- Reciprocity identifies this relabelling with Weil conjugation. -/
theorem relabel_conjugation [IsGalois F T] (t : W F) (χ : SelfTwist.X τ) (w : W T) :
    (relabel F T τ hsmooth hd hx (projection F T (galoisEmbedding F T) t) χ).val w =
      χ.val (conjugation F T t w) := by
  obtain ⟨η, rfl⟩ := (E).surjective χ
  rw [relabel, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    selfTwistsEquiv_apply, selfTwistsEquiv_apply, conjugation_lift]
  rfl

end Action

variable [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  [Polynomial.IsSplittingField F T (integralBoundaryOctic s N)]
  (b : ℕ) (hb : ramificationIndex F T * m = 4*b) (hb₀ : 0 < b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (φ : LocalAddCharData T) (hφ : φ.conductor = -1)
  (τ : FDRep ℂ (W T)) (hsmooth : smooth T τ) (hirr : LocalWeil.Irreducible T τ)
  (hd : Module.finrank ℂ τ = 3) (hn : Nat.card (SelfTwist.X τ) = 9)

local notation "ℓ" => (ϖ:T)^b
local notation "H₀" => BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ

variable (hdigits : BoundaryTwistDigits.Realizes T b φ ϖ (selfTwists T τ)
    (scaledS F T m N s hN hs ((ϖ:T)^b) (BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ))
    (scaledB F T m N s hN hs ((ϖ:T)^b) (BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ)))
  (hφg : ∀ g : T ≃ₐ[F] T, ∀ x : T, φ.character (g x) = φ.character x)
  (hx : ∀ g : T ≃ₐ[F] T, ∀ η ∈ selfTwists T τ, pull g η ∈ selfTwists T τ)

include hb₀ hφ hdigits hφg

/-- Every alternating pairing is preserved, since on the leading digits
pullback is represented by a determinant-one endomorphism of the plane. -/
theorem pairing_invariant (g : T ≃ₐ[F] T) (B : SelfTwist.X τ →* SelfTwist.X τ →* ℂˣ)
    (halt : ∀ χ, B χ χ = 1) (χ η : SelfTwist.X τ) :
    B (relabel F T τ hsmooth hd hx g χ) (relabel F T τ hsmooth hd hx g η) = B χ η := by
  obtain ⟨e, he⟩ := hdigits
  let j := selfTwistsEquiv T τ hsmooth hd
  refine BoundaryPairingTransport.invariant (BoundaryOcticPlane.finrank F T m N s hN hs ℓ H₀)
    (j.symm.trans e) B halt (relabel F T τ hsmooth hd hx g)
    (planeAction F T m N s hN hs ℓ H₀ g.symm)
    (BoundaryOcticPairing.planeAction_det F T m N s hN hs ℓ H₀ g.symm) ?_ χ η
  intro μ
  exact digit_equivariant F T m N s hN hs b hb₀ ϖ hϖ H₀ φ hφ g (hφg g)
    (selfTwists T τ) e he (j.symm μ) (j.symm (relabel F T τ hsmooth hd hx g μ))
    (relabel_pull F T τ hsmooth hd hx g μ)

include hsmooth hirr hd hn hx in
/-- The conjugate representation agrees with the original up to twisting
by a character of the upper Weil group. -/
theorem exists_twist [IsGalois F T] (t : W F) :
    ∃ α : W T →* ℂˣ,
      Nonempty (resRep (conjugation F T t).toMonoidHom τ ≅ twist τ α) := by
  letI := Module.nontrivial_of_finrank_pos hirr.2
  obtain ⟨B, hcomm, halt⟩ := SelfTwist.exists_pairing τ hirr.1
  let g := projection F T (galoisEmbedding F T) t
  exact SelfTwist.exists_projective_twist τ hd hn (conjugation F T t)
    (relabel F T τ hsmooth hd hx g) (relabel_conjugation F T τ hsmooth hd hx t)
    B hcomm (pairing_invariant F T m N s hN hs b hb hb₀ ϖ hϖ φ hφ τ hsmooth hd
      hdigits hφg hx g B halt)

end GL3LLC.BoundaryProjectiveTwist
