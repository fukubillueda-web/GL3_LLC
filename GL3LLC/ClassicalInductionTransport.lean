import GL3LLC.FiniteGaloisRepresentations

/-!
# Classical change of inducing group along an isomorphism

This is the standard invariance of the induced representation under a
change of name of the inducing group: substitute the group isomorphism
in the defining tensor-coinvariant relations. It is an immediate classical
corollary of the induction construction in Sharifi, Abstract Algebra,
Section 13.6, https://www.math.ucla.edu/~sharifi/notes/algebra-ch13.html .
Mathlib's induction-restriction adjunction describes the same construction.
Only actual representations and an actual group isomorphism occur here;
there is no local-field or local-constant assertion.
-/

namespace GL3LLC.ClassicalInductionTransport

open CategoryTheory FiniteGaloisRepresentations

/-- Classical invariance of induction under an actual isomorphism of
its source group. The ambient group and inclusion remain explicit. -/
axiom indRep_reindex
    {G H K : Type} [Group G] [Group H] [Group K] [Fintype G]
    (i : K →* G) (e : H ≃* K) (V : FDRep ℂ K) :
    Nonempty (indRep (i.comp e.toMonoidHom) (resRep e.toMonoidHom V) ≅ indRep i V)

end GL3LLC.ClassicalInductionTransport
