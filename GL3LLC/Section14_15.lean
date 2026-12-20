import GL3LLC.Core
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-!
# Sections 14 and 15: boundary arithmetic, self-twists, and tame descent glue

The construction of the boundary cubic field and its correction character uses
Newton polygons, Hensel lifting, and local representation theory. This file
checks the elementary deductions made after those inputs are available.
-/

namespace GL3LLC

/-- In the boundary theorem m=2h, prime-to-three Swan conductor m implies
that h is also prime to three. -/
theorem half_conductor_prime_to_three
    {h : Nat} (hm : ¬ 3 ∣ 2 * h) :
    ¬ 3 ∣ h := by
  intro hh
  rcases hh with ⟨q, hq⟩
  apply hm
  refine ⟨2 * q, ?_⟩
  omega

/-- The inequality h<3e in the boundary construction is exactly the
corresponding even-conductor bound m=2h<6e. -/
theorem boundary_even_conductor_bound
    {e h m : Nat} (hm : m = 2 * h) (hh : h < 3 * e) :
    m < 6 * e := by
  omega

/-- If a candidate self-twist set is contained in another, has nine elements,
and the ambient set has at most nine elements, then the two sets coincide.
This is the finite-cardinality step proving X(tau)=X(pi_T) in Proposition 15.7. -/
theorem nine_self_twists_force_equality
    {C : Type*} [DecidableEq C]
    {Xtau Xpi : Finset C}
    (hsub : Xtau ⊆ Xpi)
    (htau : Xtau.card = 9)
    (hpi : Xpi.card ≤ 9) :
    Xtau = Xpi := by
  apply Finset.eq_of_subset_of_card_le hsub
  omega

section GaloisInvariance

universe u v w

/-- Abstract form of the Galois-invariance step after Proposition 15.7.
If every Galois conjugate is isomorphic to a self-twist, and every such
self-twist is isomorphic to the original representation, transitivity gives
Galois invariance. -/
theorem galois_conjugate_isomorphic_from_self_twists
    {Rep : Type u} {Char : Type v} {H : Type w}
    (Iso : Rep → Rep → Prop)
    (htrans : ∀ {r₁ r₂ r₃}, Iso r₁ r₂ → Iso r₂ r₃ → Iso r₁ r₃)
    (twist : Rep → Char → Rep)
    (conj : Rep → H → Rep)
    (SelfTwist : Char → Prop)
    {tau : Rep}
    (hconj :
      ∀ g, ∃ chi, SelfTwist chi ∧ Iso (conj tau g) (twist tau chi))
    (hself :
      ∀ chi, SelfTwist chi → Iso (twist tau chi) tau) :
    ∀ g, Iso (conj tau g) tau := by
  intro g
  obtain ⟨chi, hchi, hg⟩ := hconj g
  exact htrans hg (hself chi hchi)

/-- Tame Swan scaling cancels because the ramification index is positive:
from e*Sw_F=e*m one recovers Sw_F=m. -/
theorem tame_swan_scaling_cancel
    {e sw m : Nat} (he : 0 < e) (h : e * sw = e * m) :
    sw = m :=
  Nat.mul_left_cancel he h

end GaloisInvariance

end GL3LLC
