import GL3LLC.Section17
import GL3LLC.Section13
import GL3LLC.Section14_15
import GL3LLC.StrictStationaryFinal
import GL3LLC.StrictKappaTransportCompatibility
import GL3LLC.BoundaryCharacterExtension
import GL3LLC.BoundaryCubeResidueCompatibility
import GL3LLC.BoundaryCanonicalResiduePhase
import GL3LLC.BoundaryTameCoefficientIntegration

/-!
# Manuscript-facing interfaces for the Section 17 reduction

`Section17` proves the reduction for types called `A`, `G`, and `C`.  This
file supplies the names and invariants used in the manuscript before applying
that reduction.  In particular, the two object types below carry rank,
irreducibility/supercuspidality, determinant or central character, Swan
conductor, and the full character-twisted epsilon-factor function.

The Weil group and smooth representation categories are not formalized in the
current repository.  Their cited mathematical content is therefore exposed
as fields of these records and of `ConcreteGL3Section17Inputs`; no field is a
claim that the final correspondence has already been constructed.

The last part contains small adapters to the strict and boundary modules.
They make the already checked arithmetic and correction-character endpoints
available under manuscript terminology without treating them as a new local
Langlands axiom.
-/

namespace GL3LLC

universe u v

/-! The following is the concrete quasi-character group used here.  It is
duplicated locally rather than importing `ConcreteSection17.lean`, whose
large correction-character dependency is not needed for this interface file.
The definitions are the same pointwise group operations used there. -/

abbrev QuasiCharacter (F : Type*) [Monoid F] := Fˣ →* ℂˣ

noncomputable def quasiCharacterInv
    {F : Type*} [Monoid F] (χ : QuasiCharacter F) : QuasiCharacter F where
  toFun x := (χ x)⁻¹
  map_one' := by simp
  map_mul' x y := by simp [map_mul, mul_comm]

def quasiCharacterMul
    {F : Type*} [Monoid F]
    (χ₁ χ₂ : QuasiCharacter F) : QuasiCharacter F := χ₁ * χ₂

@[simp] theorem quasiCharacterInv_apply
    {F : Type*} [Monoid F] (χ : QuasiCharacter F) (x : Fˣ) :
    quasiCharacterInv χ x = (χ x)⁻¹ := rfl

structure QuasiCharacterAction (X F : Type*) [Monoid F] where
  act : X → QuasiCharacter F → X
  one_act : ∀ x, act x 1 = x
  mul_act : ∀ x χ₁ χ₂,
    act (act x χ₁) χ₂ = act x (quasiCharacterMul χ₁ χ₂)

theorem QuasiCharacterAction.inv_then_act
    {X F : Type*} [Monoid F]
    (A : QuasiCharacterAction X F) (x : X) (χ : QuasiCharacter F) :
    A.act (A.act x (quasiCharacterInv χ)) χ = x := by
  rw [A.mul_act]
  have hinv : quasiCharacterMul (quasiCharacterInv χ) χ = 1 := by
    ext x
    simp [quasiCharacterMul, quasiCharacterInv_apply]
  rw [hinv, A.one_act]

theorem QuasiCharacterAction.act_then_inv
    {X F : Type*} [Monoid F]
    (A : QuasiCharacterAction X F) (x : X) (χ : QuasiCharacter F) :
    A.act (A.act x χ) (quasiCharacterInv χ) = x := by
  rw [A.mul_act]
  have hinv : quasiCharacterMul χ (quasiCharacterInv χ) = 1 := by
    ext x
    simp [quasiCharacterMul, quasiCharacterInv_apply]
  rw [hinv, A.one_act]

/-! ## The concrete mathematical classes -/

/-- A supercuspidal representation of `GL₃(F)`, at the level of data used by
the Section 17 proof.  The `rank` and `isSupercuspidal` fields make the
intended class explicit; the proof field prevents an arbitrary rank-one or
principal-series object from being silently used as a GL₃ supercuspidal. -/
structure SupercuspidalGL3 (F : Type u) [Monoid F] where
  rank : Nat
  rank_eq_three : rank = 3
  isSupercuspidal : Prop
  supercuspidal : isSupercuspidal
  centralCharacter : QuasiCharacter F
  swanConductor : Nat
  epsilonFactor : QuasiCharacter F → ℂ → ℂ

/-- An irreducible three-dimensional Weil representation of `W_F`.  The
underlying Weil action is represented by the externally supplied object
`weilAction`; its dimension, irreducibility, determinant, Swan conductor, and
epsilon factors are the exact data consumed by the manuscript's matching
relation. -/
structure IrreducibleWeil3 (F : Type u) (W : Type v) [Monoid F] where
  weilAction : W
  dimension : Nat
  dimension_eq_three : dimension = 3
  isIrreducible : Prop
  irreducible : isIrreducible
  determinant : QuasiCharacter F
  swanConductor : Nat
  epsilonFactor : QuasiCharacter F → ℂ → ℂ

/-! The relation is not an arbitrary predicate: it is exactly determinant
compatibility together with every character-twisted standard epsilon-factor
identity from the manuscript's definition of matching. -/

def GL3Matching {F : Type u} [Monoid F]
    {W : Type v} (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W) : Prop :=
  π.centralCharacter = σ.determinant ∧
    ∀ χ s, π.epsilonFactor χ s = σ.epsilonFactor χ s

/-! ## Genuine quasi-character twist actions -/

/-- The two common-twist actions used by Theorem 17.1.  The group action laws
are inherited from the actual multiplicative quasi-character group in
`ConcreteSection17`; the two rank-three object types prevent the reduction
from being instantiated with unrelated placeholder carriers. -/
structure GL3TwistingData (F : Type u) (W : Type v) [Monoid F] where
  automorphic : QuasiCharacterAction (SupercuspidalGL3 F) F
  weil : QuasiCharacterAction (IrreducibleWeil3 F W) F
  automorphicCentralCharacter_twist :
    ∀ (π : SupercuspidalGL3 F) (χ : QuasiCharacter F),
      (automorphic.act π χ).centralCharacter =
        quasiCharacterMul π.centralCharacter (χ ^ 3)
  weilDeterminant_twist :
    ∀ (σ : IrreducibleWeil3 F W) (χ : QuasiCharacter F),
      (weil.act σ χ).determinant =
        quasiCharacterMul σ.determinant (χ ^ 3)

/-- The manuscript's unramified-cubic family on both sides.  The pairing
fields are the cited unramified-cubic theorem, not the final all-conductor
bijection. -/
structure UnramifiedCubicFamily (F : Type u) (W : Type v) [Monoid F] where
  automorphicMember : SupercuspidalGL3 F → Prop
  weilMember : IrreducibleWeil3 F W → Prop
  automorphicPairing :
    ∀ (π : SupercuspidalGL3 F), automorphicMember π →
      ∃! (σ : IrreducibleWeil3 F W), GL3Matching π σ
  weilPairing :
    ∀ (σ : IrreducibleWeil3 F W), weilMember σ →
      ∃! (π : SupercuspidalGL3 F), GL3Matching π σ

/-! ## The cited hypotheses of the manuscript proof

This is a boundary contract, not a citation wrapper.  In particular,
`primeSwanMatching`, `automorphicConductorLowering`, and `weilTotality` are
manuscript-owned obligations: their declarations keep the finite-carrier,
epsilon/Swan, lowering, and comparison arguments visible until those proofs
are formalized.  The `localConverse` field is the only field whose intended
external population is the exact Hen83 rank-three local-converse interface;
the source ledger records that scope separately.  No field below may be read
as importing the final GL3 correspondence.

All non-correspondence inputs needed by the Section 17 assembly, with the
object classes and twist group fixed concretely, remain explicit fields.  They
are not silently supplied by the cited literature. -/
structure ConcreteGL3Section17Inputs
    (F : Type u) (W : Type v) [Monoid F] where
  twisting : GL3TwistingData F W
  family : UnramifiedCubicFamily F W
  matching : SupercuspidalGL3 F → IrreducibleWeil3 F W → Prop
  matching_is_local_factor_relation :
    ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W),
      matching π σ ↔ GL3Matching π σ
  matching_twist_invariant :
    ∀ π σ χ,
      matching π σ ↔
        matching (twisting.automorphic.act π χ)
          (twisting.weil.act σ χ)
  /-- Proposition 17's prime-to-three correspondence, on the automorphic
  side, in the form required by the reduction. -/
  primeSwanMatching :
    ∀ (π : SupercuspidalGL3 F), PrimeToThreePositive π.swanConductor →
      ∃! (σ : IrreducibleWeil3 F W), matching π σ
  /-- Lemma 17's automorphic conductor lowering outside the special family. -/
  automorphicConductorLowering :
    ∀ (π : SupercuspidalGL3 F), ¬ family.automorphicMember π →
      ∃ χ, PrimeToThreePositive
        (twisting.automorphic.act π χ).swanConductor
  /-- The Weil-side conductor-lowering/counting assembly.  This is the
  manuscript's combination of Weil conductor lowering, the prime-Swan
  correspondence, and the unramified-cubic pairing; it is intentionally a
  totality statement, not a bijection assumption. -/
  weilTotality : ∀ σ : IrreducibleWeil3 F W, ∃ π, matching π σ
  /-- Rank-three local converse: a fixed irreducible Weil representation
  matches at most one supercuspidal representation. -/
  localConverse :
    ∀ (σ : IrreducibleWeil3 F W) (π₁ π₂ : SupercuspidalGL3 F),
      matching π₁ σ → matching π₂ σ → π₁ = π₂

/-! ## Direct instantiation of the generic Section 17 reduction -/

theorem concrete_GL3_unique_matching
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteGL3Section17Inputs F W) :
    ∀ π, ∃! σ, D.matching π σ := by
  let inv : QuasiCharacter F → QuasiCharacter F := quasiCharacterInv
  have hInvThen :
      ∀ σ χ,
        D.twisting.weil.act
            (D.twisting.weil.act σ (inv χ)) χ = σ := by
    intro σ χ
    exact D.twisting.weil.inv_then_act σ χ
  have hTwistThen :
      ∀ σ χ,
        D.twisting.weil.act
            (D.twisting.weil.act σ χ) (inv χ) = σ := by
    intro σ χ
    exact D.twisting.weil.act_then_inv σ χ
  have hSpecial :
      ∀ (π : SupercuspidalGL3 F), D.family.automorphicMember π →
        ∃! (σ : IrreducibleWeil3 F W), D.matching π σ := by
    intro π hπ
    obtain ⟨σ, hσ, hunique⟩ := D.family.automorphicPairing π hπ
    refine ⟨σ, (D.matching_is_local_factor_relation π σ).2 hσ, ?_⟩
    intro σ' hσ'
    exact hunique σ' ((D.matching_is_local_factor_relation π σ').1 hσ')
  intro π
  exact unique_matching_after_reduction
    D.matching
    (fun a => a.swanConductor)
    D.twisting.automorphic.act
    D.twisting.weil.act
    inv
    D.family.automorphicMember
    D.matching_twist_invariant
    hInvThen
    hTwistThen
    hSpecial
    D.automorphicConductorLowering
    D.primeSwanMatching
    π

/-- The manuscript-facing Section 17 conclusion: once the cited rank-three
local converse and Weil-side totality are supplied, the concrete matching
relation is the graph of a bijection. -/
theorem concrete_GL3_bijection
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteGL3Section17Inputs F W) :
    ∃ e : SupercuspidalGL3 F ≃ IrreducibleWeil3 F W,
      ∀ π, D.matching π (e π) := by
  classical
  have hUnique :
      ∀ π, ∃! σ, D.matching π σ := concrete_GL3_unique_matching D
  choose f hf hfu using hUnique
  have hinj : Function.Injective f := by
    intro π₁ π₂ h
    apply D.localConverse (f π₁) π₁ π₂ (hf π₁)
    simpa [h] using hf π₂
  have hsurj : Function.Surjective f := by
    intro σ
    obtain ⟨π, hπ⟩ := D.weilTotality σ
    exact ⟨π, (hfu π σ hπ).symm⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun π => hf π⟩

/-! ## Bridges to the proved strict/boundary modules -/

/-- The strict mixed-characteristic correction depth is a concrete reduced
Swan datum.  This packages the checked arithmetic of Lemma 13.3 without
asserting the cited representation-theoretic construction. -/
structure StrictCorrectionDepthCertificate (e w m : Nat) where
  positive : 0 < correctionDepth w m
  belowDifferent : correctionDepth w m ≤ w
  primeToThree : ¬ 3 ∣ correctionDepth w m
  precision : correctionDepth w m + 1 ≤ 3 * e
  jetPrecision : correctionJetRadius w m + 1 ≤ e

theorem strictCorrectionDepthCertificate
    {e w m : Nat}
    (hlo : 2 * w ≤ m) (hhi : m < 3 * w) (hw : w ≤ 3 * e)
    (hprime : ¬ 3 ∣ m) :
    StrictCorrectionDepthCertificate e w m := by
  rcases correction_character_precision hlo hhi hw hprime with
    ⟨hpos, hle, hnot3, hprec, hjet⟩
  exact
    { positive := hpos
      belowDifferent := hle
      primeToThree := hnot3
      precision := hprec
      jetPrecision := hjet }

/-- Boundary arithmetic turns the manuscript's even conductor `m = 2h` into
the prime-to-three condition and the mixed-characteristic bound used by the
boundary construction. -/
theorem boundarySwanInterface
    {e h m : Nat} (hm : m = 2 * h) (hh : h < 3 * e)
    (hprime : ¬ 3 ∣ m) :
    ¬ 3 ∣ h ∧ m < 6 * e := by
  exact ⟨half_conductor_prime_to_three (by simpa [hm] using hprime),
    boundary_even_conductor_bound hm hh⟩

/-- The natural-valued tame coefficient interface is exactly the one produced
by the already proved classical tame input adapter. -/
def boundaryCoefficientInterface
    {N K L I : Type*} [Field N] [Field K] [Field L]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra N K] [Algebra N L] [Fintype I]
    (D : TameNormCoefficient.ClassicalTameConjugateInput
      N K L I)
    (V : BoundaryTameCoefficientIntegration.NatValuationModel (N := N) (K := K)) :
    BoundaryTameDescent.NormCoefficientData K N :=
  BoundaryTameCoefficientIntegration.normCoefficientData_of_classical_tame_input D V

/-! These aliases keep the already proved local endpoints visible from the
manuscript-facing interface module.  They are theorem aliases, not additional
axioms or assumptions. -/

abbrev strict_formal_stationary_residue_endpoint :=
  @StrictStationaryFinal.actual_formal_stationary_residue_endpoint

abbrev strict_truncated_correction_transport :=
  @StrictKappaTransportCompatibility.truncatedCorrectionCharacter_transport

abbrev boundary_character_extension :=
  @BoundaryCharacterExtension.existsUnique_boundary_character

abbrev boundary_cube_residue_compatibility :=
  @BoundaryCubeResidueCompatibility.initial_boundary_cube_compatibility

abbrev boundary_canonical_cube_residue_compatibility :=
  @BoundaryCanonicalResiduePhase.initial_boundary_cube_compatibility_absolute_trace

end GL3LLC
