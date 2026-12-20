import GL3LLC.FrameTrace
import GL3LLC.LaurentProjectionTrace

/-!
# The connection–residue identity in arbitrary ramification

Compute the commutator trace in two coordinates on the same lattice.
This proof applies to a purely inseparable embedding as well. It
does not use a separable trace formula or invert a derivative.
-/

open scoped LaurentSeries
namespace GL3LLC.LaurentEmbedding.Frame

open HahnSeries LaurentBoundary LaurentSupport TateTrace
noncomputable section

variable {k I : Type} [Field k] [Fintype I] (C : Frame k I)

theorem diagonal_inc (P : Op k) (j : I) (x : k⸨X⸩) :
    C.diagonal P (C.inc j x) = C.inc j (P x) := by
  classical
  rw [diagonal_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ j),C.same]
  intro i _ h
  rw [C.other i j h, map_zero, map_zero]

variable {z x : k⸨X⸩} {Z X : Matrix I I k⸨X⸩}

theorem block_expansion (hz : C.Realizes z Z) (hx : C.Realizes x X) (i j : I) :
    (C.get i).comp ((block (C.diagonal (proj k)) z x).comp (C.inc j)) =
      ∑ p, block (proj k) (Z i p) (X p j) := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    block_apply, get_diagonal, Realizes.mul C hz, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [block_apply, map_sub, get_diagonal, diagonal_inc, hx]

theorem diagonal_block_trace (hz : C.Realizes z Z) (hx : C.Realizes x X) :
    HasTrace (block (C.diagonal (proj k)) z x)
      (∑ i, ∑ p, boundary (Z i p) (X p i)) := by
  apply C.hasTrace
  · intro i j
    rw [C.block_expansion hz hx]
    exact ⟨_,HasTrace.sum Finset.univ (a := fun p => boundary (Z i p) (X p j))
      (fun _ _ => block_trace _ _)⟩
  intro i
  rw [C.block_expansion hz hx]
  exact HasTrace.sum Finset.univ fun _ _ => block_trace _ _

/-- The derivative of the multiplication matrix of x is the commutator
with differentiation in the chosen coefficient system. The residue of
its trace pairing is intrinsic. -/
theorem connection_residue (hz : C.Realizes z Z) (hx : C.Realizes x X) :
    residue (Z * X.map (LaurentSeries.derivative k)).trace =
      residue (z * LaurentSeries.derivative k x) := by
  have h := bracket_change _ (C.diagonal_integral (proj k) proj_integral)
    (C.diagonal_fix (proj k) proj_eq_self) z x _
    ((C.diagonal_block_trace hx hz).sub (C.diagonal_block_trace hz hx))
  rw [Finset.sum_comm (f := fun i p => boundary (X i p) (Z p i)), ← Finset.sum_sub_distrib]
    at h
  rw [← h,Matrix.trace,residue,coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply,coeff_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.map_apply,boundary_sub]
  rfl

end
end GL3LLC.LaurentEmbedding.Frame
