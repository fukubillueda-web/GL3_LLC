import GL3LLC.Section17IwahoriTrace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Entrywise fractional powers of the standard GL3 Iwahori radical

The depth of entry `(i,j)` in layer `r` is `ceil((r+i-j)/3)`, expressed
using integer division. This file proves the determinant depth bound
directly on matrices, and identifies layers zero, one and `3a` with the
standard Iwahori order, its radical and scalar translates of the order.
No identification with abstract ideal powers is used in the proofs.
-/

open LanglandsFirstMainLemma
open GL3LLC.Section17IwahoriTrace

namespace GL3LLC.Section17IwahoriPowers

/-- The entry depth in the standard Iwahori layer of integer index `r`. -/
def entryDepth (r : ℤ) (i j : Fin 3) : ℤ :=
  (r + (i.val : ℤ) - (j.val : ℤ) + 2) / 3

theorem entryDepth_zero (i j : Fin 3) :
    entryDepth 0 i j = if j < i then 1 else 0 := by
  unfold entryDepth
  split_ifs <;> omega

theorem entryDepth_one (i j : Fin 3) :
    entryDepth 1 i j = if j ≤ i then 1 else 0 := by
  unfold entryDepth
  split_ifs <;> omega

/-- Three steps in the Iwahori filtration shift every scalar entry depth
by one; this statement also holds at negative indices. -/
theorem entryDepth_add_three_mul (r s : ℤ) (i j : Fin 3) :
    entryDepth (r + 3 * s) i j = s + entryDepth r i j := by
  unfold entryDepth
  omega

/-- Every determinant monomial has scalar depth at least the layer index.
The equality of sums of row and column indices accounts for cancellation
of the three entry offsets. -/
theorem triple_entryDepth_bound (r : ℤ) (i j k l m n : Fin 3)
    (hsum : i.val + k.val + m.val = j.val + l.val + n.val) :
    r ≤ entryDepth r i j + entryDepth r k l + entryDepth r m n := by
  unfold entryDepth
  omega

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The concrete entrywise layer, without an abstract ideal-power interface. -/
def InIwahoriPower (r : ℤ) (X : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ i j, X i j ∈ lattice F (entryDepth r i j)

/-- Increasing the layer index strengthens the entrywise conditions. -/
theorem inIwahoriPower_antitone {r s : ℤ} (hrs : r ≤ s)
    {X : Matrix (Fin 3) (Fin 3) F} (hX : InIwahoriPower F s X) :
    InIwahoriPower F r X := by
  intro i j
  apply lattice_antitone F (show entryDepth r i j ≤ entryDepth s i j by
    unfold entryDepth
    omega)
  exact hX i j

/-- The determinant of a matrix in layer `r` lies in `p_F^r`, for every
integer `r`, including negative fractional layers. -/
theorem det_mem_lattice {r : ℤ} {X : Matrix (Fin 3) (Fin 3) F}
    (hX : InIwahoriPower F r X) : Matrix.det X ∈ lattice F r := by
  have hterm (i j k l m n : Fin 3)
      (hsum : i.val + k.val + m.val = j.val + l.val + n.val) :
      X i j * X k l * X m n ∈ lattice F r :=
    lattice_antitone F (triple_entryDepth_bound r i j k l m n hsum)
      (mul_mem_lattice F (mul_mem_lattice F (hX i j) (hX k l)) (hX m n))
  rw [Matrix.det_fin_three]
  exact sub_mem_lattice F
    (add_mem_lattice F
      (add_mem_lattice F
        (sub_mem_lattice F
          (sub_mem_lattice F (hterm 0 0 1 1 2 2 (by decide))
            (hterm 0 0 1 2 2 1 (by decide)))
          (hterm 0 1 1 0 2 2 (by decide)))
        (hterm 0 1 1 2 2 0 (by decide)))
      (hterm 0 2 1 0 2 1 (by decide)))
    (hterm 0 2 1 1 2 0 (by decide))

theorem zero_iff_integralIwahori (X : Matrix (Fin 3) (Fin 3) F) :
    InIwahoriPower F 0 X ↔ IsIntegralIwahori F X := by
  constructor
  · intro hX
    constructor
    · intro i j
      apply lattice_antitone F (show 0 ≤ entryDepth 0 i j by
        rw [entryDepth_zero]
        split_ifs <;> omega)
      exact hX i j
    · intro i j hji
      simpa only [entryDepth_zero, if_pos hji] using hX i j
  · intro hX i j
    by_cases hji : j < i
    · simpa only [entryDepth_zero, if_pos hji] using hX.2 i j hji
    · simpa only [entryDepth_zero, if_neg hji] using hX.1 i j

theorem one_iff_iwahoriRadical (X : Matrix (Fin 3) (Fin 3) F) :
    InIwahoriPower F 1 X ↔ IsIwahoriRadical F X := by
  constructor
  · intro hX
    constructor
    · intro i j
      apply lattice_antitone F (show 0 ≤ entryDepth 1 i j by
        rw [entryDepth_one]
        split_ifs <;> omega)
      exact hX i j
    · intro i j hji
      simpa only [entryDepth_one, if_pos hji] using hX i j
  · intro hX i j
    by_cases hji : j ≤ i
    · simpa only [entryDepth_one, if_pos hji] using hX.2 i j hji
    · simpa only [entryDepth_one, if_neg hji] using hX.1 i j

/-- In a positive layer, the determinant of `1+X` is congruent to one modulo
the maximal ideal. This uses the actual principal-minor expansion. -/
theorem det_one_add_sub_one_mem {r : ℤ} (hr : 0 < r)
    {X : Matrix (Fin 3) (Fin 3) F} (hX : InIwahoriPower F r X) :
    Matrix.det (1 + X) - 1 ∈ lattice F 1 := by
  have hR : IsIwahoriRadical F X :=
    (one_iff_iwahoriRadical F X).1 (inIwahoriPower_antitone F (by omega) hX)
  have htr : Matrix.trace X ∈ lattice F 1 := by
    rw [Matrix.trace_fin_three]
    exact add_mem_lattice F
      (add_mem_lattice F (hR.2 0 0 le_rfl) (hR.2 1 1 le_rfl))
      (hR.2 2 2 le_rfl)
  have hminor (i j : Fin 3) (hij : i < j) :
      X i i * X j j - X i j * X j i ∈ lattice F 1 := by
    apply sub_mem_lattice F
    · simpa using mul_mem_lattice F (hR.2 i i le_rfl) (hR.1 j j)
    · simpa using mul_mem_lattice F (hR.1 i j) (hR.2 j i (le_of_lt hij))
  have hc2 : Section17DeterminantDepth.secondCoefficient X ∈ lattice F 1 :=
    add_mem_lattice F
      (add_mem_lattice F (hminor 0 1 (by decide)) (hminor 0 2 (by decide)))
      (hminor 1 2 (by decide))
  have hdet : Matrix.det X ∈ lattice F 1 :=
    lattice_antitone F (by omega) (det_mem_lattice F hX)
  have hexp : Matrix.det (1 + X) - 1 =
      Matrix.trace X + Section17DeterminantDepth.secondCoefficient X + Matrix.det X := by
    rw [Section17DeterminantDepth.det_one_add]
    ring
  rw [hexp]
  exact add_mem_lattice F (add_mem_lattice F htr hc2) hdet

theorem ord_det_one_add_eq_zero {r : ℤ} (hr : 0 < r)
    {X : Matrix (Fin 3) (Fin 3) F} (hX : InIwahoriPower F r X) :
    ord F (Matrix.det (1 + X)) = 0 := by
  have hdiff : (0 : WithTop ℤ) < ord F (Matrix.det (1 + X) - 1) := by
    have hmem := det_one_add_sub_one_mem F hr hX
    exact lt_of_lt_of_le (by norm_num : (0 : WithTop ℤ) < (1 : ℤ)) hmem
  have hne : ord F (Matrix.det (1 + X) - 1) ≠ ord F 1 := by
    simpa only [ord_one] using ne_of_gt hdiff
  have hsum := ord_add_eq_min F hne
  simpa only [sub_add_cancel, ord_one, min_eq_right hdiff.le] using hsum

theorem det_one_add_ne_zero {r : ℤ} (hr : 0 < r)
    {X : Matrix (Fin 3) (Fin 3) F} (hX : InIwahoriPower F r X) :
    Matrix.det (1 + X) ≠ 0 :=
  (ord_ne_top_iff F).1 (by rw [ord_det_one_add_eq_zero F hr hX]; simp)

/-- Thus every `1+X` from a positive layer is an invertible matrix. -/
theorem isUnit_one_add {r : ℤ} (hr : 0 < r)
    {X : Matrix (Fin 3) (Fin 3) F} (hX : InIwahoriPower F r X) :
    IsUnit (1 + X) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_one_add_ne_zero F hr hX))

/-- Multiplication by `pi^a` translates the layer index by `3a`. -/
theorem uniformizer_pow_smul_mem {r : ℤ} {X : Matrix (Fin 3) (Fin 3) F}
    (hX : InIwahoriPower F r X) (a : ℕ) (pi : F) (hpi : ord F pi = 1) :
    InIwahoriPower F (r + 3 * (a : ℤ)) (pi ^ a • X) := by
  have hpow : pi ^ a ∈ lattice F (a : ℤ) := by
    rw [mem_lattice, ord_pow, hpi]
    simp
  intro i j
  change pi ^ a * X i j ∈ lattice F (entryDepth (r + 3 * (a : ℤ)) i j)
  rw [entryDepth_add_three_mul]
  exact mul_mem_lattice F hpow (hX i j)

/-- The manuscript equality `P^(3a) = pi^a A` for the concrete standard
Iwahori layer and order. The reverse inclusion uses division by the actual
uniformizer power and its exact normalized order. -/
theorem three_mul_iff_uniformizer_pow_smul
    (a : ℕ) (pi : F) (hpi : ord F pi = 1)
    (X : Matrix (Fin 3) (Fin 3) F) :
    InIwahoriPower F (3 * (a : ℤ)) X ↔
      ∃ Y : Matrix (Fin 3) (Fin 3) F,
        IsIntegralIwahori F Y ∧ X = pi ^ a • Y := by
  have hpow : ord F (pi ^ a) = ((a : ℤ) : WithTop ℤ) := by
    rw [ord_pow, hpi]
    simp
  have hpow0 : pi ^ a ≠ 0 := (ord_ne_top_iff F).1 (by rw [hpow]; simp)
  constructor
  · intro hX
    let Y : Matrix (Fin 3) (Fin 3) F := (pi ^ a)⁻¹ • X
    have hY : InIwahoriPower F 0 Y := by
      intro i j
      change (pi ^ a)⁻¹ * X i j ∈ lattice F (entryDepth 0 i j)
      have hij : X i j ∈ lattice F ((a : ℤ) + entryDepth 0 i j) := by
        simpa only [← entryDepth_add_three_mul, zero_add] using hX i j
      simpa only [div_eq_mul_inv, mul_comm] using
        (div_mem_lattice_iff F (pi ^ a) (X i j) (a : ℤ) (entryDepth 0 i j) hpow).2 hij
    refine ⟨Y, (zero_iff_integralIwahori F Y).1 hY, ?_⟩
    dsimp [Y]
    rw [smul_smul, mul_inv_cancel₀ hpow0, one_smul]
  · rintro ⟨Y, hY, rfl⟩
    simpa only [zero_add] using
      uniformizer_pow_smul_mem F ((zero_iff_integralIwahori F Y).2 hY) a pi hpi

end GL3LLC.Section17IwahoriPowers

#print axioms GL3LLC.Section17IwahoriPowers.det_mem_lattice
#print axioms GL3LLC.Section17IwahoriPowers.zero_iff_integralIwahori
#print axioms GL3LLC.Section17IwahoriPowers.one_iff_iwahoriRadical
#print axioms GL3LLC.Section17IwahoriPowers.three_mul_iff_uniformizer_pow_smul
#print axioms GL3LLC.Section17IwahoriPowers.det_one_add_sub_one_mem
#print axioms GL3LLC.Section17IwahoriPowers.ord_det_one_add_eq_zero
#print axioms GL3LLC.Section17IwahoriPowers.isUnit_one_add
