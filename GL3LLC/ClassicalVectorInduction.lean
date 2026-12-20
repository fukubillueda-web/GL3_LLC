import GL3LLC.VectorIntertwining
import GL3LLC.IwahoriQuotient
import GL3LLC.Section17Supercuspidal

/-!
# The vector-valued compact induction criterion

Bushnell, Effective local Langlands correspondence (Bus14),
author draft §1.1 pp. 3–4, Proposition on p. 4.
https://maths.dur.ac.uk/events/Meetings/LMS/2011/GRAF11/papers/bushnell.pdf

We specialize to GL₃ and finite-dimensional inducing spaces with a
common open subgroup fixing every vector. The support and action in
VectorInduction are those of §1.1 since the inducing subgroup is open.
IntertwinesAt conjugates the target action. Conjugating the intersection
and replacing g by its inverse gives the source's convention, with the
same self-intertwining criterion.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.ClassicalIntertwining

open GodementJacquet Section17Supercuspidal VectorInduction IwahoriNormalizer

/-- Bus14 §1.1, applied only to the inducing representation itself. -/
axiom vector_compact_induction (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (J : Subgroup (Group3 F))
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Λ : Representation ℂ J V) (hirr : Λ.IsIrreducible)
    (ho : IsOpen (J : Set (Group3 F)))
    (hs : ∃ U : Subgroup (Group3 F), IsOpen (U : Set (Group3 F)) ∧ U ≤ J ∧
      ∀ j : J, j.val ∈ U → ∀ v, Λ j v = v)
    (hc : ∃ C : Set (Group3 F), IsCompact C ∧ ∀ g ∈ J, ∃ t : Fˣ, ∃ k ∈ C,
      g = scalars F t * k)
    (hi : ∀ g, IntertwinesAt J Λ Λ g ↔ g ∈ J) :
    IsSupercuspidal (rep J Λ)

end GL3LLC.ClassicalIntertwining
