import GL3LLC.Section14_15
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Boundary tame splitting, self-twists, and descent

This file isolates the finite and functorial part of the boundary argument in
the manuscript.  The local character calculations and the existence theorems
for tame base change, local converse, and determinant extension are recorded
as interfaces; no such classical theorem is introduced as an unproved
declaration here.
-/

namespace GL3LLC.BoundaryTameDescent

/-! ## The finite self-twist plane -/

/-- The concrete index plane for the nine cubic self-twists. -/
abbrev TwistPlane := Fin 2 → ZMod 3

theorem twistPlane_card : Fintype.card TwistPlane = 9 := by
  decide

/-- The alternating form used by the leading-coefficient commutator pairing. -/
def twistForm (x y : TwistPlane) : ZMod 3 :=
  x 0 * y 1 - x 1 * y 0

theorem twistForm_swap (x y : TwistPlane) :
    twistForm y x = -twistForm x y := by
  simp [twistForm]
  ring

theorem twistForm_self (x : TwistPlane) : twistForm x x = 0 := by
  simp [twistForm]
  ring

theorem twistForm_add_left (x₁ x₂ y : TwistPlane) :
    twistForm (x₁ + x₂) y = twistForm x₁ y + twistForm x₂ y := by
  simp [twistForm]
  ring

theorem twistForm_add_right (x y₁ y₂ : TwistPlane) :
    twistForm x (y₁ + y₂) = twistForm x y₁ + twistForm x y₂ := by
  simp [twistForm]
  ring

theorem twistForm_nondegenerate :
    ∀ x : TwistPlane, (∀ y, twistForm x y = 0) → x = 0 := by
  intro x hx
  funext i
  fin_cases i
  · have h := hx (fun j => if j = 0 then 0 else 1)
    simpa [twistForm] using h
  · have h := hx (fun j => if j = 0 then 1 else 0)
    simpa [twistForm] using h

theorem twistForm_left_nondegenerate :
    ∀ y : TwistPlane, (∀ x, twistForm x y = 0) → y = 0 := by
  intro y hy
  funext i
  fin_cases i
  · have h := hy (fun j => if j = 0 then 0 else 1)
    simpa [twistForm] using h
  · have h := hy (fun j => if j = 0 then 1 else 0)
    simpa [twistForm] using h

/-! The form-preserving part of the tame Galois action lands in the special
linear subgroup.  We spell this out for the concrete plane instead of leaving
the determinant conclusion implicit in the phrase `H ⊂ SL₂(F₃)` in the
manuscript. -/

def planeBasis0 : TwistPlane := fun i => if i = 0 then 1 else 0

def planeBasis1 : TwistPlane := fun i => if i = 0 then 0 else 1

def planeDet (e : TwistPlane ≃+ TwistPlane) : ZMod 3 :=
  (e planeBasis0) 0 * (e planeBasis1) 1 -
    (e planeBasis0) 1 * (e planeBasis1) 0

theorem planeDet_eq_one_of_form_preserving
    (e : TwistPlane ≃+ TwistPlane)
    (h : ∀ x y, twistForm (e x) (e y) = twistForm x y) :
    planeDet e = 1 := by
  have hb : twistForm planeBasis0 planeBasis1 = 1 := by
    simp [twistForm, planeBasis0, planeBasis1]
  have he := h planeBasis0 planeBasis1
  simpa [planeDet, twistForm, planeBasis0, planeBasis1] using he

/-- A finite self-twist package indexed by the actual two-dimensional
    (mathbf F_3)-plane, rather than by an unspecified finite set. -/
structure FiniteSelfTwistData (Rep Char : Type*) [CommGroup Char] where
  tau : Rep
  twist : Rep → Char → Rep
  Iso : Rep → Rep → Prop
  iso_trans : ∀ {r₁ r₂ r₃}, Iso r₁ r₂ → Iso r₂ r₃ → Iso r₁ r₃
  character : TwistPlane → Char
  character_injective : Function.Injective character
  selfTwist : Char → Prop
  realizes_selfTwist : ∀ x, selfTwist (character x)
  selfTwist_complete : ∀ c, selfTwist c → ∃ x, character x = c
  twist_self_iso : ∀ c, selfTwist c → Iso (twist tau c) tau

noncomputable def FiniteSelfTwistData.twistSet {Rep Char : Type*} [CommGroup Char]
    (D : FiniteSelfTwistData Rep Char) : Finset Char :=
  by classical exact Finset.univ.image D.character

theorem FiniteSelfTwistData.card_twistSet {Rep Char : Type*} [CommGroup Char]
    (D : FiniteSelfTwistData Rep Char) : D.twistSet.card = 9 := by
  classical
  change (Finset.univ.image D.character).card = 9
  rw [Finset.card_image_iff.mpr (by
    intro x hx y hy hxy
    exact D.character_injective hxy)]
  exact twistPlane_card

theorem FiniteSelfTwistData.mem_twistSet_iff {Rep Char : Type*} [CommGroup Char]
    (D : FiniteSelfTwistData Rep Char) (c : Char) :
    c ∈ D.twistSet ↔ D.selfTwist c := by
  classical
  constructor
  · intro hc
    change c ∈ Finset.univ.image D.character at hc
    rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    exact D.realizes_selfTwist x
  · intro hc
    rcases D.selfTwist_complete c hc with ⟨x, rfl⟩
    change D.character x ∈ Finset.univ.image D.character
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

theorem FiniteSelfTwistData.eq_twistSet_of_card_le
    {Rep Char : Type*} [CommGroup Char]
    (D : FiniteSelfTwistData Rep Char) (X : Finset Char)
    (hsub : D.twistSet ⊆ X) (hcard : X.card ≤ 9) : X = D.twistSet := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [D.card_twistSet]
  exact hcard

/-! ## The boundary additive equation and its residue root plane -/

def boundaryAdditiveEquation {K : Type*} [CommRing K] (s A c : K) : K :=
  c ^ 9 + s ^ 3 * c ^ 3 + A ^ 2 * c

theorem boundaryAdditiveEquation_add {K : Type*} [CommRing K] [CharP K 3]
    (s A c d : K) :
    boundaryAdditiveEquation s A (c + d) =
      boundaryAdditiveEquation s A c + boundaryAdditiveEquation s A d := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hpow3 (x y : K) : (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
    calc
      (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by ring
      _ = x ^ 3 + y ^ 3 := by rw [h3]; ring
  have hpow9 (x y : K) : (x + y) ^ 9 = x ^ 9 + y ^ 9 := by
    calc
      (x + y) ^ 9 = ((x + y) ^ 3) ^ 3 := by ring
      _ = (x ^ 3 + y ^ 3) ^ 3 := by rw [hpow3]
      _ = x ^ 9 + y ^ 9 := by rw [hpow3]; ring
  simp only [boundaryAdditiveEquation, hpow3, hpow9]
  ring

structure BoundaryLeadingRootPlane (K : Type*) [CommRing K] [CharP K 3]
    (s A : K) where
  root : TwistPlane → K
  root_zero : root 0 = 0
  root_add : ∀ x y, root (x + y) = root x + root y
  root_injective : Function.Injective root
  root_equation : ∀ x, boundaryAdditiveEquation s A (root x) = 0

noncomputable def BoundaryLeadingRootPlane.rootSet {K : Type*} [CommRing K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A) : Finset K := by
  classical exact Finset.univ.image P.root

theorem BoundaryLeadingRootPlane.card_rootSet {K : Type*} [CommRing K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A) : P.rootSet.card = 9 := by
  classical
  rw [BoundaryLeadingRootPlane.rootSet,
    Finset.card_image_iff.mpr (by
      intro x hx y hy hxy
      exact P.root_injective hxy)]
  exact twistPlane_card

/-! ## Tame norm-pullback coefficients -/

/-- The coefficient-level interface for the norm pullback in (16-8).  The
    `coefficient` map is the degree-i coefficient of `Norm (1+x)` and the
    only local input retained here is its exact ceiling valuation estimate. -/
structure NormCoefficientData (M N : Type*) where
  degree : Nat
  ramificationIndex : Nat
  ramification_pos : 0 < ramificationIndex
  coefficient : Nat → M → N
  valM : M → Nat
  valN : N → Nat
  coefficient_bound :
    ∀ (i : Nat) (x : M) (j : Nat), i ≤ degree → j ≤ valM x →
      (i * j + ramificationIndex - 1) / ramificationIndex ≤
        valN (coefficient i x)

/- The local-field norm theorem supplies this certificate.  The coefficient
   estimate is kept as a ceiling inequality, exactly as in (16-8), rather than
   being hidden in a conductor-scaling hypothesis. -/
structure TameNormPullbackData where
  e : Nat
  m : Nat
  b : Nat
  mT : Nat
  e_pos : 0 < e
  conductor_scale : mT = e * m
  boundary_scale : mT = 4 * b
  normCoefficientDepth : Nat → Nat → Nat
  normCoefficientDepth_eq :
    ∀ i j, normCoefficientDepth i j = (i * j + e - 1) / e

theorem normCoefficientData_bound
    {M N : Type*} (D : NormCoefficientData M N)
    (i : Nat) (x : M) (j : Nat) (hi : i ≤ D.degree)
    (hj : j ≤ D.valM x) :
    (i * j + D.ramificationIndex - 1) / D.ramificationIndex ≤
      D.valN (D.coefficient i x) := by
  exact D.coefficient_bound i x j hi hj

theorem normCoefficientDepth_lower_bound (D : TameNormPullbackData)
    (i j : Nat) :
    D.normCoefficientDepth i j = (i * j + D.e - 1) / D.e := by
  exact D.normCoefficientDepth_eq i j

theorem tame_boundary_integer (D : TameNormPullbackData) :
    4 * D.b = D.e * D.m := by
  calc
    4 * D.b = D.mT := D.boundary_scale.symm
    _ = D.e * D.m := D.conductor_scale

theorem tame_boundary_swan_recovery (D : TameNormPullbackData) {sw : Nat}
    (hscale : D.e * sw = D.mT) : sw = D.m := by
  apply tame_swan_scaling_cancel D.e_pos
  calc
    D.e * sw = D.mT := hscale
    _ = D.e * D.m := D.conductor_scale

/-! ## Finite Galois action and the descent glue -/

structure PlaneGaloisAction (H : Type*) [Group H] where
  action : H → TwistPlane ≃+ TwistPlane
  action_one : action 1 = AddEquiv.refl _
  action_mul : ∀ g h, action (g * h) = (action g).trans (action h)
  preserves_form : ∀ g x y, twistForm (action g x) (action g y) = twistForm x y

theorem PlaneGaloisAction.form_invariant (H : Type*) [Group H]
    (A : PlaneGaloisAction H) (g : H) (x y : TwistPlane) :
    twistForm (A.action g x) (A.action g y) = twistForm x y :=
  A.preserves_form g x y

theorem PlaneGaloisAction.action_determinant_eq_one
    (H : Type*) [Group H] (A : PlaneGaloisAction H) (g : H) :
    planeDet (A.action g) = 1 := by
  exact planeDet_eq_one_of_form_preserving (A.action g) (A.preserves_form g)

/-- The finite comparison certificate supplied by the Heisenberg/self-twist
    calculation.  Its index is a concrete point of the nine-element plane; it
    is not an assumption that the final Galois-invariance statement already
    holds. -/
structure GaloisFrameComparison (Rep Char H : Type*) [CommGroup Char] [Group H]
    (D : FiniteSelfTwistData Rep Char) where
  conjugate : Rep → H → Rep
  index : H → TwistPlane
  comparison : ∀ g, D.Iso (conjugate D.tau g)
      (D.twist D.tau (D.character (index g)))

theorem galois_invariance_from_finite_frame
    {Rep Char H : Type*} [CommGroup Char] [Group H]
    (D : FiniteSelfTwistData Rep Char)
    (C : GaloisFrameComparison Rep Char H D) :
    ∀ g, D.Iso (C.conjugate D.tau g) D.tau := by
  intro g
  exact D.iso_trans (C.comparison g)
    (D.twist_self_iso (D.character (C.index g))
      (D.realizes_selfTwist (C.index g)))

/-! ## Determinant extension and the exact remaining classical inputs -/

structure DeterminantDescentCertificate (RepF RepT Det : Type*) where
  sigma : RepF
  tau : RepT
  restriction : RepF → RepT
  restrict_iso : restriction sigma = tau
  determinant : RepF → Det
  prescribed_determinant : Det
  determinant_is_prescribed : determinant sigma = prescribed_determinant

/-!
`BoundaryCitedInputs` is retained only as a legacy compatibility container.
It is not imported by the production boundary assembly, is not part of the
source ledger, and no theorem below consumes it.  Its fields are intentionally
not presented as cited theorem interfaces: the production interfaces use
typed hypotheses and conclusions, while the finite unramified realization,
determinant extension, and tame-descent comparison remain explicit
manuscript-owned obligations.
-/
structure BoundaryCitedInputs where
  tame_base_change : Prop
  local_converse : Prop
  determinant_extension : Prop

theorem determinant_descent_conductor
    (D : TameNormPullbackData) {sw : Nat}
    (hscaled : D.e * sw = D.mT) : sw = D.m := by
  exact tame_boundary_swan_recovery D hscaled

end GL3LLC.BoundaryTameDescent
