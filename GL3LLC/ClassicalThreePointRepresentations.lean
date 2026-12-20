import GL3LLC.FiniteGaloisRepresentations
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/-!
# Classical decomposition of a transitive three-point permutation action

The external input is a standard corollary of the finite-group
representation theory in R. Sharifi, *Abstract Algebra*, Chapter 13:
Example 13.3.8 (the permutation representation of `S₃`), §13.6 on induction,
Example 13.6.7 (induction of the trivial representation), and Corollary
13.6.13 (Frobenius reciprocity):
https://www.math.ucla.edu/~sharifi/notes/algebra-ch13.html .

The statement below is a corollary, not a verbatim theorem from that source.
A transitive permutation group on three points is `C₃` or `S₃`. In the
first case its permutation representation is the sum of the three cyclic
characters. In the second, the standard two-dimensional summand is induced
from a nontrivial character of `A₃`, and an odd permutation conjugates that
character to its inverse. Pullback through the actual action homomorphism
gives the formulation for an action with a possible kernel.

Every representation, character, kernel, and isomorphism below is an
actual Mathlib object. No field invariant, local constant, or epsilon
identity is included in this external input.
-/

namespace GL3LLC.ClassicalThreePointRepresentations

open CategoryTheory FiniteGaloisRepresentations
open scoped Classical

/-- **Classical finite-group input.** The two possible decompositions of
a transitive action on three points, distinguished by its actual sign
character. In the nontrivial-sign case the subgroup is exactly the kernel
of that sign, and the character has exact order three. -/
axiom three_point_representation_decomposition
    (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X]
    (hcard : Fintype.card X = 3) :
    ((permutationSign G X = 1) →
      ∃ eta : G →* ℂˣ,
        (∀ g : G, eta g ^ 3 = 1) ∧
        Nonempty (permRep G X ≅
          sumRep (lineRep (1 : G →* ℂˣ))
            (sumRep (lineRep eta) (lineRep (eta⁻¹))))) ∧
    ((permutationSign G X ≠ 1) →
      let H := (permutationSign G X).ker
      ∃ eta : H →* ℂˣ,
        orderOf eta = 3 ∧
        H.index = 2 ∧
        Nonempty (permRep G X ≅
          sumRep (lineRep (1 : G →* ℂˣ))
            (indRep H.subtype (lineRep eta))) ∧
        Nonempty (indRep H.subtype (lineRep (1 : H →* ℂˣ)) ≅
          sumRep (lineRep (1 : G →* ℂˣ)) (lineRep (permutationSign G X))) ∧
        (∀ g : G, g ∉ H → ∀ h h' : H,
          (h' : G) = g * (h : G) * g⁻¹ → eta h' = (eta h)⁻¹))

/-- The pointwise cubic identity required by the local-character
application follows from exact order three. -/
theorem cube_eq_one_of_orderOf_eq_three
    {G : Type} [Group G] (eta : G →* ℂˣ) (heta : orderOf eta = 3) (g : G) :
    eta g ^ 3 = 1 := by
  have hpow : eta ^ 3 = 1 := by simpa only [heta] using pow_orderOf_eq_one eta
  exact DFunLike.congr_fun hpow g

end GL3LLC.ClassicalThreePointRepresentations
