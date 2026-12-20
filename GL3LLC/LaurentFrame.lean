import GL3LLC.LaurentEmbeddingBasis
import GL3LLC.LaurentSupport
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Splittings of a Laurent series lattice

A splitting is a linear coordinate system identifying the integral
lattice with a direct sum of integral lattices. We obtain it from a
substitution of arbitrary positive order, also in the inseparable case.
-/

open scoped LaurentSeries

namespace GL3LLC.LaurentEmbedding

open HahnSeries
noncomputable section

variable {k I : Type} [Field k] [Fintype I]

structure Frame (k I : Type) [Field k] [Fintype I] where
  inc : I → k⸨X⸩ →ₗ[k] k⸨X⸩
  get : I → k⸨X⸩ →ₗ[k] k⸨X⸩
  same : ∀ i x, get i (inc i x) = x
  other : ∀ i j, i ≠ j → ∀ x, get i (inc j x) = 0
  restore : ∀ x, ∑ i, inc i (get i x) = x
  integral : ∀ x, 0 ≤ x.orderTop ↔ ∀ i, 0 ≤ (get i x).orderTop

def Frame.Realizes (C : Frame k I) (x : k⸨X⸩) (A : Matrix I I k⸨X⸩) : Prop :=
  ∀ i j f, C.get i (x * C.inc j f) = A i j * f

theorem Frame.Realizes.mul (C : Frame k I) {x : k⸨X⸩} {A : Matrix I I k⸨X⸩}
    (h : C.Realizes x A) (i : I) (y : k⸨X⸩) :
    C.get i (x*y) = ∑ j, A i j * C.get j y := by
  conv_lhs => rw [← C.restore y]
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => h i j _

variable (T : k⸨X⸩) (hT : 0 < T.order)

theorem coords_scalar (x y : k⸨X⸩) (i : Fin T.order.toNat) :
    coords T hT (embed T hT x * y) i = x * coords T hT y i := by
  have he : embed T hT x * y = expansion T hT (fun j => x * coords T hT y j) := by
    rw [expansion_apply]
    simp only [map_mul, mul_assoc, ← Finset.mul_sum]
    rw [← expansion_apply, expansion_coords]
  rw [he, coords_expansion]

def getCoeff (i : Fin T.order.toNat) : k⸨X⸩ →ₗ[k] k⸨X⸩ where
  toFun x := coords T hT x i
  map_add' x y := by simp
  map_smul' c x := by
    rw [← C_mul_eq_smul, ← embed_C T hT c,coords_scalar,C_mul_eq_smul,RingHom.id_apply]

def includeCoeff (i : Fin T.order.toNat) : k⸨X⸩ →ₗ[k] k⸨X⸩ where
  toFun x := embed T hT x * single (i.val:ℤ) 1
  map_add' x y := by rw [map_add, add_mul]
  map_smul' c x := by rw [← C_mul_eq_smul,map_mul,embed_C,mul_assoc,C_mul_eq_smul,RingHom.id_apply]

theorem get_include (i j : Fin T.order.toNat) (x : k⸨X⸩) :
    getCoeff T hT i (includeCoeff T hT j x) = (Pi.single j x : Fin T.order.toNat → k⸨X⸩) i := by
  change coords T hT (embed T hT x * single (j.val : ℤ) 1) i = _
  rw [← expansion_single,coords_expansion]

theorem coordinates_integral (x : k⸨X⸩) :
    0 ≤ x.orderTop ↔ ∀ i, 0 ≤ (coords T hT x i).orderTop := by
  rw [← WithTop.coe_zero,coords_orderTop_iff]
  apply forall_congr'
  intro i
  rw [Int.ediv_eq_zero_of_lt (show 0 ≤ 0+T.order-1-(i.val:ℤ) by omega)
    (show 0+T.order-1-(i.val:ℤ) < T.order by omega),WithTop.coe_zero]

variable (e : I ≃ Fin T.order.toNat)

def frame : Frame k I where
  inc j := includeCoeff T hT (e j)
  get i := getCoeff T hT (e i)
  same i x := by rw [get_include,Pi.single_eq_same]
  other i j h x := by rw [get_include,Pi.single_eq_of_ne (e.injective.ne h)]
  restore x := (Equiv.sum_comp e (fun i => includeCoeff T hT i (getCoeff T hT i x))).trans
    (expansion_coords T hT x)
  integral x := (coordinates_integral T hT x).trans (by
    constructor
    · exact fun h i => h (e i)
    intro h j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact h i)

theorem frame_realizes (x : k⸨X⸩) (A : Matrix I I k⸨X⸩)
    (h : ∀ i j, A i j = coords T hT (x * single ((e j).val:ℤ) 1) (e i)) :
    (frame T hT e).Realizes x A := by
  intro i j f
  change coords T hT (x * (embed T hT f * single ((e j).val:ℤ) 1)) (e i) = A i j * f
  rw [mul_left_comm,coords_scalar,h,mul_comm]

theorem frame_scalar [DecidableEq I] (x : k⸨X⸩) :
    (frame T hT e).Realizes (embed T hT x) (Matrix.scalar I x) := by
  apply frame_realizes
  intro i j
  change _ = getCoeff T hT (e i) (includeCoeff T hT (e j) x)
  rw [get_include]
  by_cases h : i = j
  · subst j
    simp
  simp [h]

end
end GL3LLC.LaurentEmbedding
