import GL3LLC.FiniteIrreducible
import GL3LLC.RegularProjector

/-!
# Regular irreducible classes

Occurrence of a specified subgroup character is preserved by
isomorphisms. The regularity condition can thus be tested on any
representative of a class.
-/

namespace GL3LLC.FiniteIrreducible

open CompactLineCriterion

variable {G : Type} [Group G] (H : Subgroup G) (S : Set (H →* ℂˣ))

/-- The restriction of a representative contains one of the selected weights. -/
def Regular (c : Class G) : Prop :=
  ∃ A : Irrep G, A.cls = c ∧ ∃ χ ∈ S, Occurs A.rep H χ

theorem regular_cls_iff (A : Irrep G) :
    Regular H S A.cls ↔ ∃ χ ∈ S, Occurs A.rep H χ := by
  constructor
  · rintro ⟨B,he,χ,hχ,v,hv,hw⟩
    obtain ⟨e⟩ := (Irrep.cls_eq_iff B A).mp he
    refine ⟨χ,hχ,e.toLinearEquiv v, (map_ne_zero_iff e.toLinearEquiv
      e.toLinearEquiv.injective).mpr hv, ?_⟩
    intro k
    rw [← map_smul, ← hw]
    exact (Representation.IntertwiningMap.isIntertwining B.rep A.rep
      e.toIntertwiningMap k.val v).symm
  · exact fun h => ⟨A,rfl,h⟩

end GL3LLC.FiniteIrreducible
