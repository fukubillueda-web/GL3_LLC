import GL3LLC.Section17ConductorLoweringAssembly
import Mathlib.Tactic

/-!
# The one-step automorphic conductor-lowering calculation

This file is deliberately separate from `Section17ConductorLoweringAssembly`.
That file iterates a one-step certificate; the present file proves the
certificate from the local calculation in the proof of
`lem:automorphic-conductor-lowering`.

The three representation-theoretic facts which are not proved here are named
explicitly in the certificate:

* `deep_simple_character` is the deep restriction formula cited to Bus14,
  Section 6.5;
* `extension_of_finite_unit_character` is the standard extension of the
  character of the finite unit quotient;
* `iwahori_fixed_conductor_bound` is the standard Iwahori-fixed conductor
  bound.

The determinant cancellation from the displayed coefficient hypotheses, the
fixed-vector deduction, and the strict Nat inequality are proved below.
The matrix expansion and its valuation bounds are separate obligations.  In particular, the certificate does
not contain a field called `one_step_lowering`.
-/

namespace GL3LLC

universe u v w

section

variable {F : Type u} {X : Type v} {V : Type w}
variable [CommRing F] [Zero V] [MulAction ℂˣ V]

/-! ## The local one-step certificate -/

structure AutomorphicLoweringLocalData where
  twisting : QuasiCharacterAction (SupercuspidalGL3 F) F
  pi : SupercuspidalGL3 F
  m : Nat
  swan_eq : pi.swanConductor = m
  /-- The integer chosen in the manuscript. -/
  a : Nat
  a_pos : 0 < a
  m_eq_three_mul_a : m = 3 * a

  /-- The depth layers of the Iwahori order, viewed through the scalar chart. -/
  depth : Nat → Set F
  depth_antitone : ∀ {r s}, r ≤ s → depth s ⊆ depth r
  depth_add : ∀ {r x y}, x ∈ depth r → y ∈ depth r → x + y ∈ depth r
  onePlus : F → Fˣ
  /- No additive law is imposed on this chart: actual principal units
      multiply with the quadratic error `x * y`. -/

  /-- The matrix coefficients of `X` in the determinant expansion. -/
  U : Set X
  det : X → Fˣ
  tr : X → F
  c₂ : X → F
  c₃ : X → F
  det_expansion : ∀ {x}, x ∈ U →
    det x = onePlus (tr x + c₂ x + c₃ x)
  tr_mem : ∀ {x}, x ∈ U → tr x ∈ depth a
  c₂_mem : ∀ {x}, x ∈ U → c₂ x ∈ depth (2 * a)
  c₃_mem : ∀ {x}, x ∈ U → c₃ x ∈ depth (3 * a)

  /-- The scalar parameter and the additive character in the simple-character formula. -/
  betaValue : X → F
  b : F
  psi : AddChar F ℂˣ
  theta : X → ℂˣ

  /-- Bus14, Section 6.5, in the deep range. -/
  deep_simple_character : ∀ {x}, x ∈ U →
    theta x = psi (betaValue x)
  /-- The scalar approximation of `beta` at the required depth. -/
  beta_scalar_approx : ∀ {x}, x ∈ U →
    psi (betaValue x) = psi (b * tr x)

  /-- The additive character is trivial on the error layer after scaling by `b`. -/
  b_psi_trivial_deeper : ∀ {y}, y ∈ depth (a + 1) → psi (b * y) = 1

  /-- The finite unit character extension, with its restriction displayed. -/
  extension_of_finite_unit_character :
    ∃ chi : QuasiCharacter F, ∀ {y}, y ∈ depth a →
      chi (onePlus y) = psi (b * y)

  /- The following fields expose the simple-type vector only far enough to
     prove that cancellation gives a fixed vector. -/
  vector : V
  vector_ne_zero : vector ≠ 0
  /-- The actual simple-character eigenvalue on the chosen vector. -/
  representation_action : X → V → V
  representation_action_on_vector : ∀ {x}, x ∈ U →
    representation_action x vector = theta x • vector
  /-- Twisting by a character acts on the determinant on this vector. -/
  twisted_action : QuasiCharacter F → X → V → V
  twisted_action_formula : ∀ (chi : QuasiCharacter F) {x}, x ∈ U →
    twisted_action chi x vector = chi (det x) • representation_action x vector

  /-- Cited Iwahori-fixed conductor bound. -/
  iwahori_fixed_conductor_bound : ∀ (chi : QuasiCharacter F),
    (∃ z : V, z ≠ 0 ∧ ∀ {x}, x ∈ U → twisted_action chi x z = z) →
      (twisting.act pi chi).swanConductor ≤ m - 1

end

namespace AutomorphicLoweringLocalData

variable {F : Type u} {X : Type v} {V : Type w}
variable [CommRing F] [Zero V] [MulAction ℂˣ V]
variable (D : AutomorphicLoweringLocalData (F := F) (X := X) (V := V))

/-! ## The coefficient-depth arithmetic -/

theorem chosen_a_is_m_div_three : D.a = D.m / 3 := by
  rw [D.m_eq_three_mul_a]
  simp

theorem c₂_mem_a_succ {x : X} (hx : x ∈ D.U) :
    D.c₂ x ∈ D.depth (D.a + 1) := by
  have ha : 0 < D.a := D.a_pos
  exact D.depth_antitone (by omega) (D.c₂_mem hx)

theorem c₃_mem_a_succ {x : X} (hx : x ∈ D.U) :
    D.c₃ x ∈ D.depth (D.a + 1) := by
  have ha : 0 < D.a := D.a_pos
  exact D.depth_antitone (by omega) (D.c₃_mem hx)

theorem trace_plus_coefficients_mem_a {x : X} (hx : x ∈ D.U) :
    D.tr x + D.c₂ x + D.c₃ x ∈ D.depth D.a := by
  have ha : 0 < D.a := D.a_pos
  apply D.depth_add
  · exact D.depth_add (D.tr_mem hx)
      (D.depth_antitone (by omega) (D.c₂_mem hx))
  · exact D.depth_antitone (by omega) (D.c₃_mem hx)

/-! ## The determinant cancellation -/

theorem determinant_character_cancels
    (chi : QuasiCharacter F)
    (hchi : ∀ {y}, y ∈ D.depth D.a →
      chi (D.onePlus y) = D.psi (D.b * y))
    {x : X} (hx : x ∈ D.U) :
    chi (D.det x) = D.psi (D.b * D.tr x) := by
  rw [D.det_expansion hx, hchi (D.trace_plus_coefficients_mem_a hx)]
  have hc₂ := D.b_psi_trivial_deeper (D.c₂_mem_a_succ hx)
  have hc₃ := D.b_psi_trivial_deeper (D.c₃_mem_a_succ hx)
  rw [show D.b * (D.tr x + D.c₂ x + D.c₃ x) =
      D.b * D.tr x + D.b * D.c₂ x + D.b * D.c₃ x by ring]
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hc₂, hc₃]
  simp

theorem theta_eq_determinant_character
    (chi : QuasiCharacter F)
    (hchi : ∀ {y}, y ∈ D.depth D.a →
      chi (D.onePlus y) = D.psi (D.b * y))
    {x : X} (hx : x ∈ D.U) :
    D.theta x = chi (D.det x) := by
  rw [D.deep_simple_character hx, D.beta_scalar_approx hx]
  exact (D.determinant_character_cancels chi hchi hx).symm

/-! ## Cancellation produces the fixed vector -/

theorem inverse_twist_has_fixed_vector
    (chi : QuasiCharacter F)
    (hchi : ∀ {y}, y ∈ D.depth D.a →
      chi (D.onePlus y) = D.psi (D.b * y)) :
    ∃ z : V, z ≠ 0 ∧
      ∀ {x}, x ∈ D.U →
        D.twisted_action (quasiCharacterInv chi) x z = z := by
  refine ⟨D.vector, D.vector_ne_zero, ?_⟩
  intro x hx
  rw [D.twisted_action_formula (quasiCharacterInv chi) hx,
    D.representation_action_on_vector hx]
  rw [← mul_smul]
  have hcancel := D.theta_eq_determinant_character chi hchi hx
  have hinv : quasiCharacterInv chi (D.det x) * D.theta x = 1 := by
    rw [hcancel]
    simp [quasiCharacterInv_apply]
  rw [hinv, one_smul]

/-! ## The manuscript-new one-step theorem -/

theorem one_step_conductor_lowering :
    ∃ chi : QuasiCharacter F,
      (D.twisting.act D.pi (quasiCharacterInv chi)).swanConductor <
        D.pi.swanConductor := by
  obtain ⟨chi, hchi⟩ := D.extension_of_finite_unit_character
  have hfixed := D.inverse_twist_has_fixed_vector chi hchi
  have hbound := D.iwahori_fixed_conductor_bound
    (quasiCharacterInv chi) hfixed
  have hm_pos : 0 < D.m := by
    have ha : 0 < D.a := D.a_pos
    rw [D.m_eq_three_mul_a]
    omega
  have hstrict :
      (D.twisting.act D.pi (quasiCharacterInv chi)).swanConductor < D.m := by
    omega
  exact ⟨chi, by simpa [D.swan_eq] using hstrict⟩

end AutomorphicLoweringLocalData

end GL3LLC
