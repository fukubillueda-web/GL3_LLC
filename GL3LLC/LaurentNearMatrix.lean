import GL3LLC.LaurentCubicBasis
import GL3LLC.IwahoriTraceDual

/-!
# Nearby cubic Laurent embeddings in the Iwahori filtration

A column represents a Laurent series in the ordered basis X², X, 1.
Switching the parameter in its coefficients gives a first-order bound
and a Taylor expansion with a second-order remainder. Applying these
estimates to the columns of the multiplication operator gives the
matrix comparison, without any separability hypothesis.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.LaurentEmbedding.Extension

open HahnSeries Section17IwahoriPowers
noncomputable section

variable {k : Type} [Field k] [Finite k]
  (T U : k⸨X⸩) (hT : 0 < T.order) (hU : 0 < U.order)
  (h3 : T.order = 3) (h3' : U.order = 3)

local notation "M₀" => matrix T hT h3
local notation "M₁" => matrix U hU h3'
local notation "Mat" => Matrix (Fin 3) (Fin 3) k⸨X⸩

omit [Finite k] in
/-- Recover a Laurent series from the indicated column. -/
def column (j : Fin 3) : Mat →+ k⸨X⸩ where
  toFun A := ∑ i, embed T hT (A i j) * single (2 - (i.val : ℤ)) 1
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

omit [Finite k] in
theorem column_apply (j : Fin 3) (A : Mat) :
    column T hT j A = ∑ i, embed T hT (A i j) * single (2 - (i.val : ℤ)) 1 := rfl

omit [Finite k] in
private theorem index_int (i : Fin 3) :
    ((cubicIndex T h3 i).val : ℤ) = 2 - (i.val : ℤ) := by
  rw [cubicIndex_val]
  omega

omit [Finite k] in
include h3 in
private theorem column_frame (j : Fin 3) (A : Mat) :
    column T hT j A = ∑ i, (frame T hT (cubicIndex T h3)).inc i (A i j) := by
  change _ = ∑ i, embed T hT (A i j) * single ((cubicIndex T h3 i).val : ℤ) 1
  simp only [index_int]
  rfl

omit [Finite k] in
theorem column_get (i j : Fin 3) (A : Mat) :
    (frame T hT (cubicIndex T h3)).get i (column T hT j A) = A i j := by
  rw [column_frame T hT h3, map_sum, Finset.sum_eq_single i, Frame.same]
  · intro l _ hl
    exact Frame.other _ _ _ hl.symm _
  · simp

theorem column_matrix (x : k⸨X⸩) (j : Fin 3) :
    column T hT j (M₀ x) = x * single (2 - (j.val : ℤ)) 1 := by
  rw [column_frame T hT h3]
  simp only [matrix_apply, index_int]
  exact (frame T hT (cubicIndex T h3)).restore _

theorem column_mul (x : k⸨X⸩) (j : Fin 3) (A : Mat) :
    column T hT j (M₀ x * A) = x * column T hT j A := by
  rw [column_frame T hT h3 j (M₀ x * A)]
  conv_rhs => rw [← (frame T hT (cubicIndex T h3)).restore (x * column T hT j A)]
  simp only [Frame.Realizes.mul _ (realizes T hT h3 x), column_get, Matrix.mul_apply]

theorem lattice_iff (r : ℤ) (x : k⸨X⸩) : x ∈ lattice k⸨X⸩ r ↔ AtLeast r x := by
  rw [Fourier.laurent_mem_lattice_iff]
  exact ⟨AtLeast.of_coeff, fun h => h.coeff⟩

include h3 in
/-- Columns in the ordered basis express exactly the entrywise depth
conditions of the Iwahori lattice. -/
theorem column_iff (r : ℤ) (A : Mat) :
    InIwahoriPower k⸨X⸩ r A ↔
      ∀ j : Fin 3, AtLeast (r + (2 - (j.val : ℤ))) (column T hT j A) := by
  rw [InIwahoriPower, forall_comm]
  apply forall_congr'
  intro j
  rw [AtLeast, coords_orderTop_iff T hT]
  apply (cubicIndex T h3).forall_congr
  intro i
  have hget := column_get T hT h3 i j A
  change coords T hT (column T hT j A) (cubicIndex T h3 i) = A i j at hget
  rw [lattice_iff, AtLeast, hget, index_int]
  rw [show (r + (2-(j.val:ℤ)) + T.order - 1 - (2-(i.val:ℤ))) / T.order =
    entryDepth r i j by rw [h3]; unfold entryDepth; omega]

theorem matrix_mem_iff (r : ℤ) (x : k⸨X⸩) :
    InIwahoriPower k⸨X⸩ r (M₀ x) ↔ AtLeast r x := by
  rw [matrix, CubicIwahoriBasis.emb_mem_iff, mem_lattice, order_identify,
    ← mem_lattice, lattice_iff]

theorem matrix_mem (x : k⸨X⸩) : InIwahoriPower k⸨X⸩ x.order (M₀ x) :=
  (matrix_mem_iff T hT h3 _ _).mpr (AtLeast.of_order _)

theorem matrix_mul (x y : k⸨X⸩) : M₀ (x*y) = M₀ x * M₀ y := by
  rw [matrix, map_mul, map_mul]

theorem matrix_sub (x y : k⸨X⸩) : M₀ (x-y) = M₀ x - M₀ y := by
  rw [matrix, map_sub, map_sub]

theorem matrix_one : M₀ 1 = 1 := by
  rw [matrix, map_one, map_one]

/-- Differentiating all the scalar entries costs three Iwahori layers. -/
theorem map_derivative_mem {r : ℤ} {A : Mat} (hA : InIwahoriPower k⸨X⸩ r A) :
    InIwahoriPower k⸨X⸩ (r-3) (A.map (LaurentSeries.derivative k)) := by
  intro i j
  rw [lattice_iff, Matrix.map_apply,
    show entryDepth (r-3) i j = entryDepth r i j - 1 by unfold entryDepth; omega]
  exact ((lattice_iff _ _).mp (hA i j)).derivative

variable (a : ℤ) (ha : 0 < a) (hc : (a : WithTop ℤ) ≤ (U/T-1).orderTop)

include h3 in
private theorem entry_bound {A : Mat} {r b : ℤ} {i j : Fin 3}
    (hA : InIwahoriPower k⸨X⸩ r A) (hz : A i j ≠ 0) {y : k⸨X⸩}
    (he : AtLeast (T.order * (A i j).order + b) y) :
    AtLeast (r + b + (2 - (j.val : ℤ))) (y * single (2 - (i.val : ℤ)) 1) := by
  apply (he.mul (show AtLeast (2-(i.val:ℤ)) (single (2-(i.val:ℤ)) (1:k)) from
    orderTop_single_le)).weaken
  have h := (lattice_iff _ _).mp (hA i j)
  rw [AtLeast, ← order_eq_orderTop_of_ne_zero hz, WithTop.coe_le_coe, entryDepth] at h
  rw [h3]
  omega

include ha hc h3 in
theorem column_close {A : Mat} {r : ℤ} (hA : InIwahoriPower k⸨X⸩ r A) (j : Fin 3) :
    AtLeast (r + a + (2 - (j.val : ℤ))) (column U hU j A - column T hT j A) := by
  simp only [column_apply, ← Finset.sum_sub_distrib]
  apply AtLeast.sum
  intro i _
  rw [← sub_mul]
  by_cases hz : A i j = 0
  · simp [hz, AtLeast]
  have he : AtLeast (T.order * (A i j).order + a) (embed U hU (A i j) - embed T hT (A i j)) :=
    embed_close T U hT hU a ha hc _
  exact entry_bound T h3 hA hz he

include ha hc h3 in
theorem column_taylor {A : Mat} {r : ℤ} (hA : InIwahoriPower k⸨X⸩ r A) (j : Fin 3) :
    AtLeast (r + 2*a + (2 - (j.val : ℤ)))
      (column U hU j A - column T hT j A -
        (U-T) * column T hT j (A.map (LaurentSeries.derivative k))) := by
  simp only [column_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Matrix.map_apply]
  apply AtLeast.sum
  intro i _
  rw [← sub_mul, ← mul_assoc, ← sub_mul]
  by_cases hz : A i j = 0
  · simp [hz, AtLeast]
  have he : AtLeast (T.order * (A i j).order + 2*a)
      (embed U hU (A i j) - embed T hT (A i j) -
        (U-T) * embed T hT (LaurentSeries.derivative k (A i j))) :=
    embed_taylor T U hT hU a ha hc _
  exact entry_bound T h3 hA hz he

omit [Finite k] in
private theorem reverse_bound {r : ℤ} {x : k⸨X⸩} (hx : AtLeast r x) :
    AtLeast r (-x) := by simpa only [zero_sub] using (AtLeast.zero r).sub hx

omit [Finite k] in
include hT hc in
theorem delta_close : AtLeast (T.order + a) (U-T) := by
  rw [show U - T = T * (U/T - 1) by
    rw [mul_sub, mul_div_cancel₀ _ (parameter_ne_zero T hT), mul_one]]
  exact (AtLeast.of_order T).mul hc

include hc in
theorem delta_mem : InIwahoriPower k⸨X⸩ (3 + a) (M₀ (U-T)) :=
  (matrix_mem_iff T hT h3 _ _).mpr ((delta_close T U hT a hc).weaken (by omega))

include ha hc in
/-- The two multiplication matrices agree to relative depth a. -/
theorem matrix_close (x : k⸨X⸩) :
    InIwahoriPower k⸨X⸩ (x.order + a) (M₁ x - M₀ x) := by
  rw [column_iff T hT h3]
  intro j
  have h := reverse_bound (column_close T U hT hU h3 a ha hc (matrix_mem U hU h3' x) j)
  rw [neg_sub, column_matrix U hU h3'] at h
  rwa [map_sub, column_matrix T hT h3]

include ha hc in
private theorem matrix_taylor_aux (x : k⸨X⸩) :
    InIwahoriPower k⸨X⸩ (x.order + 2*a)
      (M₁ x - M₀ x + M₀ (U-T) * (M₁ x).map (LaurentSeries.derivative k)) := by
  rw [column_iff T hT h3]
  intro j
  have h := reverse_bound (column_taylor T U hT hU h3 a ha hc (matrix_mem U hU h3' x) j)
  rw [column_matrix U hU h3', neg_sub] at h
  rw [map_add, map_sub, column_matrix T hT h3, column_mul]
  convert h using 1
  abel

include ha hc in
/-- The linear term of the change of embedding is the negative of
multiplication by U-T times the entrywise derivative. -/
theorem matrix_taylor (x : k⸨X⸩) :
    InIwahoriPower k⸨X⸩ (x.order + 2*a)
      (M₁ x - M₀ x + M₀ (U-T) * (M₀ x).map (LaurentSeries.derivative k)) := by
  have h₁ := matrix_taylor_aux T U hT hU h3 h3' a ha hc x
  have h₂ := IwahoriTraceDual.mul_mem _ (delta_mem T U hT h3 a hc)
    (map_derivative_mem (matrix_close T U hT hU h3 h3' a ha hc x))
  rw [show 3+a + (x.order+a-3) = x.order+2*a by omega,
    Matrix.map_sub _ (map_sub _), mul_sub] at h₂
  rw [show M₁ x - M₀ x + M₀ (U-T) * (M₀ x).map (LaurentSeries.derivative k) =
    (M₁ x - M₀ x + M₀ (U-T) * (M₁ x).map (LaurentSeries.derivative k)) -
      (M₀ (U-T) * (M₁ x).map (LaurentSeries.derivative k) -
        M₀ (U-T) * (M₀ x).map (LaurentSeries.derivative k)) by abel]
  intro i j
  rw [Matrix.sub_apply]
  exact sub_mem (h₁ i j) (h₂ i j)

omit [Finite k] in
private theorem inv_order (x : k⸨X⸩) (hx : x ≠ 0) :
    (x⁻¹).order = -x.order := by
  simpa only [zpow_neg_one, mul_neg_one] using order_zpow x hx (-1)

include ha hc in
theorem matrix_ratio (x : k⸨X⸩) (hx : x ≠ 0) :
    InIwahoriPower k⸨X⸩ a (M₀ (x⁻¹) * M₁ x - 1) := by
  have h := IwahoriTraceDual.mul_mem _ (matrix_mem T hT h3 (x⁻¹))
    (matrix_close T U hT hU h3 h3' a ha hc x)
  rwa [inv_order x hx, neg_add_cancel_left, mul_sub,
    ← matrix_mul, inv_mul_cancel₀ hx, matrix_one] at h

include ha hc in
theorem matrix_ratio_taylor (x : k⸨X⸩) (hx : x ≠ 0) :
    InIwahoriPower k⸨X⸩ (2*a)
      (M₀ (x⁻¹) * M₁ x - 1 + M₀ ((U-T)/x) * (M₀ x).map (LaurentSeries.derivative k)) := by
  have h := IwahoriTraceDual.mul_mem _ (matrix_mem T hT h3 (x⁻¹))
    (matrix_taylor T U hT hU h3 h3' a ha hc x)
  rwa [inv_order x hx, neg_add_cancel_left, mul_add, mul_sub,
    ← matrix_mul, inv_mul_cancel₀ hx, matrix_one, ← mul_assoc, ← matrix_mul,
    inv_mul_eq_div] at h

omit [Finite k] in
include hT hU ha hc in
theorem beta_close (β : k⸨X⸩) : AtLeast (β.order+a) (β*T/U - β) := by
  have hd := delta_close T U hT a hc
  have hi := AtLeast.of_order U⁻¹
  rw [inv_order U (parameter_ne_zero U hU), order_congr T U hT hU a ha hc] at hi
  rw [show β*T/U - β = -(β * (U-T) * U⁻¹) by
    rw [div_eq_mul_inv, mul_sub, sub_mul, mul_assoc β U, mul_inv_cancel₀ (parameter_ne_zero U hU)]
    ring]
  exact (reverse_bound (((AtLeast.of_order β).mul hd).mul hi)).weaken (by omega)

include ha hc in
/-- In the nearby model the parameter changes from β to βT/U. -/
theorem matrix_beta (m : ℤ) (β : k⸨X⸩) (hβ : β.order = -m) :
    InIwahoriPower k⸨X⸩ (a-m) (M₁ (β*T/U) - M₀ β) := by
  have h₁ := (matrix_mem_iff U hU h3' _ _).mpr (beta_close T U hT hU a ha hc β)
  have h₂ := matrix_close T U hT hU h3 h3' a ha hc β
  rw [matrix_sub] at h₁
  rw [show a-m = β.order+a by omega, ← sub_add_sub_cancel (M₁ (β*T/U)) (M₁ β) (M₀ β)]
  intro i j
  rw [Matrix.add_apply]
  exact add_mem (h₁ i j) (h₂ i j)

end
end GL3LLC.LaurentEmbedding.Extension
