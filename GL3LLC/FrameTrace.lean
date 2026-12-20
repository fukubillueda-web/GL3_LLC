import GL3LLC.TateTrace
import GL3LLC.LaurentFrame

/-!
# Finite-rank trace in a Laurent frame

A frame gives coordinates in a finite direct sum of Laurent series
spaces. A finite-rank matrix of operators has trace equal to the sum
of its diagonal traces. Applying one operator to every coordinate
preserves its lattice projection properties.
-/

open scoped LaurentSeries

namespace GL3LLC.LaurentEmbedding.Frame

open TateTrace

noncomputable section

variable {k I : Type} [Field k] [Fintype I] (C : Frame k I)

/-- Reassemble the finite-rank blocks. Off-diagonal blocks have trace zero
because their input projection kills their output inclusion. -/
theorem hasTrace (f : k⸨X⸩ →ₗ[k] k⸨X⸩) (d : I → k)
    (h : ∀ i j, ∃ t, HasTrace ((C.get i).comp (f.comp (C.inc j))) t)
    (hd : ∀ i, HasTrace ((C.get i).comp (f.comp (C.inc i))) (d i)) :
    HasTrace f (∑ i, d i) := by
  classical
  let B (i j : I) := (C.inc i).comp (((C.get i).comp (f.comp (C.inc j))).comp (C.get j))
  have hb (i j : I) : HasTrace (B i j) (if i = j then d i else 0) := by
    split_ifs with hij
    · subst j
      exact (hd i).sandwich (C.inc i) (C.get i) (LinearMap.ext (C.same i))
    obtain ⟨_,ht⟩ := h i j
    exact ht.sandwich_zero (C.inc i) (C.get j) (LinearMap.ext (C.other j i (Ne.symm hij)))
  have he : (∑ i, ∑ j, B i j) = f := by
    ext x
    simp only [LinearMap.sum_apply, B, LinearMap.comp_apply, ← map_sum, C.restore]
  have ht := HasTrace.sum Finset.univ fun i _ =>
    HasTrace.sum Finset.univ fun j _ => hb i j
  simpa only [he, Finset.sum_ite_eq, Finset.mem_univ, if_true] using ht

/-- Apply P separately in every coordinate. -/
def diagonal (P : k⸨X⸩ →ₗ[k] k⸨X⸩) : k⸨X⸩ →ₗ[k] k⸨X⸩ :=
  ∑ i, (C.inc i).comp (P.comp (C.get i))

variable (P : k⸨X⸩ →ₗ[k] k⸨X⸩)

theorem diagonal_apply (x : k⸨X⸩) :
    C.diagonal P x = ∑ i, C.inc i (P (C.get i x)) := by
  rw [diagonal, LinearMap.sum_apply]
  rfl

theorem get_diagonal (i : I) (x : k⸨X⸩) :
    C.get i (C.diagonal P x) = P (C.get i x) := by
  rw [diagonal_apply, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), C.same]
  exact fun j _ h => C.other i j h.symm _

theorem diagonal_integral (hp : ∀ x, 0 ≤ (P x).orderTop) (x : k⸨X⸩) :
    0 ≤ (C.diagonal P x).orderTop := by
  apply (C.integral _).mpr
  intro i
  rw [get_diagonal]
  exact hp _

theorem diagonal_fix (hp : ∀ x : k⸨X⸩, 0 ≤ x.orderTop → P x = x)
    (x : k⸨X⸩) (hx : 0 ≤ x.orderTop) : C.diagonal P x = x := by
  rw [diagonal_apply]
  exact (Finset.sum_congr rfl fun i _ =>
    congrArg (C.inc i) (hp _ ((C.integral x).mp hx i))).trans (C.restore x)

end
end GL3LLC.LaurentEmbedding.Frame
