import GL3LLC.IwahoriGradedTrace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The invariant line for the cubic plane

In residue characteristic three, the diagonal lies in the sum-zero
plane. On the quotient by the diagonal, the cyclic rotation fixes this
plane's image pointwise and every difference of a vector and its rotation
lies in that image. This proves the uniqueness and Lagrangian claims
in `lem:even-adapted-character-model`.
-/

namespace GL3LLC.InvariantCubicPlane

open Module IwahoriGradedTrace

noncomputable section

variable (k : Type*) [Field k]

/-- The diagonal line of scalar digits. -/
def D : Submodule k (Fin 3 → k) := Submodule.span k {fun _ => (1 : k)}

private def total : (Fin 3 → k) →ₗ[k] k where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

/-- The plane of digits with zero sum. -/
def P : Submodule k (Fin 3 → k) := LinearMap.ker (total k)

theorem finrank_P : finrank k (P k) = 2 := by
  have hr : LinearMap.range (total k) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    exact ⟨![c, 0, 0], by simp [total, Fin.sum_univ_three]⟩
  have h := (total k).finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_self, finrank_pi, Fintype.card_fin] at h
  unfold P
  omega

theorem mem_D (x : Fin 3 → k) : x ∈ D k ↔ ∀ i, x i = x 0 := by
  rw [D, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩ i
    rfl
  · intro hx
    exact ⟨x 0, by ext i; simp [hx i]⟩

theorem mem_P (x : Fin 3 → k) : x ∈ P k ↔ ∑ i, x i = 0 := Iff.rfl

/-- The space of digits modulo the scalar diagonal. -/
abbrev Q := (Fin 3 → k) ⧸ D k

/-- The image of the sum-zero plane in the quotient. -/
def line : Submodule k (Q k) := (P k).map (D k).mkQ

theorem finrank_D : finrank k (D k) = 1 :=
  finrank_span_singleton (by
    intro he
    have h := congrFun he 0
    exact one_ne_zero h)

theorem finrank_Q : finrank k (Q k) = 2 := by
  have h := (D k).finrank_quotient_add_finrank
  rw [finrank_D, finrank_pi, Fintype.card_fin] at h
  unfold Q
  omega

/-- The permutation of the digits for conjugation by a uniformizer.
The resulting digit `y` satisfies `y ∘ rotate 1 = x`. -/
def cyclic : Module.End k (Fin 3 → k) where
  toFun x := x ∘ rotate 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cyclic_rotate (x : Fin 3 → k) : cyclic k x ∘ rotate 1 = x := by
  funext i
  fin_cases i <;> rfl

/-- Cyclic rotation descends to the quotient by the diagonal. -/
def rotation : Module.End k (Q k) :=
  (D k).mapQ (D k) (cyclic k) (by
    intro x hx
    apply (mem_D k _).mpr
    intro i
    have h := (mem_D k x).mp hx
    exact (h (rotate 2 i)).trans (h (rotate 2 0)).symm)

theorem rotation_mkQ (x : Fin 3 → k) :
    rotation k ((D k).mkQ x) = (D k).mkQ (cyclic k x) := rfl

/-- The square gives the opposite orientation, precomposition by `rotate 1`. -/
theorem rotation_sq_mkQ (x : Fin 3 → k) :
    rotation k (rotation k ((D k).mkQ x)) = (D k).mkQ (x ∘ rotate 1) := by
  rw [rotation_mkQ, rotation_mkQ]
  apply congrArg (D k).mkQ
  funext i
  fin_cases i <;> rfl

theorem rotation_cube (w : Q k) : rotation k (rotation k (rotation k w)) = w := by
  obtain ⟨x, rfl⟩ := (D k).mkQ_surjective w
  rw [rotation_mkQ, rotation_sq_mkQ, cyclic_rotate]

/-- Invariance can equivalently be checked in the opposite orientation. -/
theorem stable_iff_rotate_one (W : Submodule k (Q k)) :
    (∀ w ∈ W, rotation k w ∈ W) ↔
      ∀ x, (D k).mkQ x ∈ W → (D k).mkQ (x ∘ rotate 1) ∈ W := by
  constructor
  · intro h x hx
    rw [← rotation_sq_mkQ]
    exact h _ (h _ hx)
  · intro h w hw
    have hs : ∀ z ∈ W, rotation k (rotation k z) ∈ W := by
      intro z hz
      obtain ⟨x, rfl⟩ := (D k).mkQ_surjective z
      rw [rotation_sq_mkQ]
      exact h x hz
    simpa only [rotation_cube] using hs _ (hs w hw)

/-- A nonzero direction of the plane modulo the diagonal. -/
def v : Q k := (D k).mkQ ![0, 1, -1]

theorem v_ne_zero : v k ≠ 0 := by
  rw [v, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero, mem_D]
  exact fun he => one_ne_zero (he 1)

theorem v_mem_line : v k ∈ line k :=
  Submodule.mem_map.mpr ⟨![0, 1, -1], by rw [mem_P, Fin.sum_univ_three]; simp, rfl⟩

variable [CharP k 3]

private theorem three_eq_zero : (3 : k) = 0 := by
  rw [← Nat.cast_three, CharP.cast_eq_zero k 3]

theorem D_le_P : D k ≤ P k := by
  intro x hx
  rw [mem_D] at hx
  rw [mem_P, Fin.sum_univ_three, hx 1, hx 2]
  linear_combination x 0 * three_eq_zero k

theorem mkQ_mem_line_iff (x : Fin 3 → k) : (D k).mkQ x ∈ line k ↔ x ∈ P k := by
  rw [← Submodule.mem_comap, line, Submodule.comap_map_eq, Submodule.ker_mkQ,
    sup_eq_left.mpr (D_le_P k)]

/-- In the plane, one difference of coordinates determines the class. -/
theorem mkQ_eq_smul (x : Fin 3 → k) (hx : x ∈ P k) :
    (D k).mkQ x = (x 1 - x 0) • v k := by
  rw [mem_P, Fin.sum_univ_three] at hx
  rw [v, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_D]
  intro i
  fin_cases i
  · rfl
  · change x 1 - (x 1 - x 0) * 1 = x 0 - (x 1 - x 0) * 0
    ring
  · change x 2 - (x 1 - x 0) * -1 = x 0 - (x 1 - x 0) * 0
    linear_combination hx - x 0 * three_eq_zero k

theorem line_eq_span : line k = Submodule.span k {v k} := by
  apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr (v_mem_line k))
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
  exact Submodule.mem_span_singleton.mpr ⟨x 1 - x 0, (mkQ_eq_smul k x hx).symm⟩

theorem finrank_line : finrank k (line k) = 1 := by
  rw [line_eq_span, finrank_span_singleton (v_ne_zero k)]

/-- Subtracting the identity from the rotation leaves a rank-one operator
whose coefficient is the sum of the three digits. -/
theorem rotation_sub_mkQ (x : Fin 3 → k) :
    rotation k ((D k).mkQ x) - (D k).mkQ x = (∑ i, x i) • v k := by
  have hx : cyclic k x - x ∈ P k := by
    rw [mem_P, Fin.sum_univ_three]
    change x 1 - x 0 + (x 2 - x 1) + (x 0 - x 2) = 0
    ring
  rw [rotation_mkQ, ← map_sub, mkQ_eq_smul k _ hx, Fin.sum_univ_three]
  congr 1
  change x 2 - x 1 - (x 1 - x 0) = x 0 + x 1 + x 2
  linear_combination -x 1 * three_eq_zero k

theorem rotation_sub_mem (w : Q k) : rotation k w - w ∈ line k := by
  obtain ⟨x, rfl⟩ := (D k).mkQ_surjective w
  rw [rotation_sub_mkQ]
  exact (line k).smul_mem _ (v_mem_line k)

/-- The fixed subspace is precisely the plane modulo scalar digits. -/
theorem fixed_iff (w : Q k) : rotation k w = w ↔ w ∈ line k := by
  obtain ⟨x, rfl⟩ := (D k).mkQ_surjective w
  rw [← sub_eq_zero, rotation_sub_mkQ, smul_eq_zero, or_iff_left (v_ne_zero k),
    mkQ_mem_line_iff, mem_P]

theorem invariant (w : Q k) (hw : w ∈ line k) : rotation k w ∈ line k :=
  ((fixed_iff k w).mpr hw).symm ▸ hw

/-- Every invariant line contains a nonzero fixed vector. -/
theorem unique (W : Submodule k (Q k)) (hdim : finrank k W = 1)
    (hstable : ∀ w ∈ W, rotation k w ∈ W) : W = line k := by
  have hn : W ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hdim
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨z, hz, hz', hz0⟩ : ∃ z ∈ W, z ∈ line k ∧ z ≠ 0 := by
    by_cases he : rotation k w = w
    · exact ⟨w, hw, (fixed_iff k w).mp he, hw0⟩
    · exact ⟨rotation k w - w, W.sub_mem (hstable w hw) hw, rotation_sub_mem k w,
        sub_ne_zero.mpr he⟩
  have hspan (U : Submodule k (Q k)) (hd : finrank k U = 1) (hu : z ∈ U) :
      Submodule.span k {z} = U :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
      (by rw [hd, finrank_span_singleton hz0])
  exact (hspan W hdim hz).symm.trans (hspan _ (finrank_line k) hz')

theorem existsUnique_invariant_line :
    ∃! W : Submodule k (Q k), finrank k W = 1 ∧ ∀ w ∈ W, rotation k w ∈ W :=
  ⟨line k, ⟨finrank_line k, invariant k⟩, fun W hw => unique k W hw.1 hw.2⟩

variable (B : LinearMap.BilinForm k (Q k)) (ha : B.IsAlt) (hn : B.Nondegenerate)

include ha in
/-- Any alternating bilinear form vanishes on the image of the plane. -/
theorem isotropic : line k ≤ B.orthogonal (line k) := by
  intro x hx
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  rw [line_eq_span, Submodule.mem_span_singleton] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, ha.self_eq_zero,
    mul_zero, mul_zero]

include ha hn in
/-- For a nondegenerate alternating form, the invariant line is equal to
its orthogonal complement. -/
theorem lagrangian : B.orthogonal (line k) = line k := by
  refine (Submodule.eq_of_le_of_finrank_le (isotropic k B ha) ?_).symm
  rw [LinearMap.BilinForm.finrank_orthogonal hn, finrank_line, finrank_Q]

include ha hn in
theorem maximal_isotropic (W : Submodule k (Q k)) (hle : line k ≤ W)
    (hW : W ≤ B.orthogonal W) : W = line k := by
  have hw := hW.trans (LinearMap.BilinForm.orthogonal_le hle)
  rw [lagrangian k B ha hn] at hw
  exact le_antisymm hw hle

end

end GL3LLC.InvariantCubicPlane
