import Mathlib.Data.Fintype.EquivFin

/-!
# Core abstractions for the GL3 local Langlands verification

This file contains only small logical interfaces used to check the glue of the
paper.  It does not encode the analytic or representation-theoretic inputs.
-/

namespace GL3LLC

universe u v

/-- The relation saying that an automorphic object and a Weil object have the
same determinant/central character and all character-twisted local factors. -/
abbrev Matching (A : Type u) (G : Type v) := A → G → Prop

/-- The conductor has reached the terminal range used in Section 17: either it
is zero, or it is positive and prime to three. -/
def ReducedConductor (n : Nat) : Prop :=
  n = 0 ∨ (0 < n ∧ ¬ 3 ∣ n)

/-- The nonzero terminal range used after the unramified-cubic case has been
excluded. -/
def PrimeToThreePositive (n : Nat) : Prop :=
  0 < n ∧ ¬ 3 ∣ n

/-- Data for the normalized finite matching argument in Section 17. -/
structure FiniteMatchingData (A : Type u) (G : Type v)
    [Fintype A] [Fintype G] where
  relation : Matching A G
  leftTotal : ∀ a, ∃ g, relation a g
  rightUnique : ∀ g a₁ a₂, relation a₁ g → relation a₂ g → a₁ = a₂
  cardEq : Fintype.card A = Fintype.card G

end GL3LLC
