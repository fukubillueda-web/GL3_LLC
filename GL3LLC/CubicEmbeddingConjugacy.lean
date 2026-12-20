import GL3LLC.AutomorphicShift
import GL3LLC.IwahoriUnits

/-!
# Iwahori conjugacy for the totally ramified cubic embedding

Suppose that an algebra embedding sends the maximal ideal of the cubic
field into the Iwahori radical. Products and central scalars give the
corresponding inclusion in every integer layer. Evaluation on the last
coordinate vector then identifies the two lattice chains. In particular
the matrix taking the reversed power basis to its resulting columns,
and its inverse, both belong to the Iwahori order. No separability or
choice of an abstract conjugating element is needed.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicEmbeddingConjugacy

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers Section17IwahoriTrace

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (e : E →ₐ[F] Mat F)
  (hrad : ∀ x : E, x ∈ lattice E 1 → IsIwahoriRadical F (e x))

omit [ValuativeExtension F E] [Module.Finite F E] in
include hrad in
private theorem positive_layer (n : ℕ) (x : E) (hx : x ∈ lattice E ((n : ℤ) + 1)) :
    InIwahoriPower F ((n : ℤ) + 1) (e x) := by
  induction n generalizing x with
  | zero =>
    simpa using (one_iff_iwahoriRadical F _).mpr (hrad x (by simpa using hx))
  | succ n ih =>
    obtain ⟨a, ha⟩ := exists_ord_eq E 1
    have ha0 := (ord_ne_top_iff E).mp (by rw [ha]; simp)
    have h1 := (one_iff_iwahoriRadical F _).mpr (hrad a ((mem_lattice E).mpr ha.ge))
    have h2 : x / a ∈ lattice E ((n : ℤ) + 1) := by
      rw [div_mem_lattice_iff E _ _ _ _ ha]
      exact lattice_antitone E (by omega) hx
    have h := IwahoriTraceDual.mul_mem F h1 (ih _ h2)
    rw [← map_mul, mul_div_cancel₀ _ ha0,
      show 1 + ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) + 1 by omega] at h
    exact h

include hdeg hres hrad in
/-- The radical condition implies compatibility with all fractional layers.
The shifted index is positive after division by a suitable scalar. -/
theorem map_layer (r : ℤ) (x : E) (hx : x ∈ lattice E r) :
    InIwahoriPower F r (e x) := by
  have hram := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hdeg, hres, mul_one] at hram
  let s := (r - 1) / 3
  let n := (r - 1) % 3
  have hr : r = (n.toNat : ℤ) + 1 + 3 * s := by unfold n s; omega
  obtain ⟨a, ha⟩ := exists_ord_eq F s
  have haE : ord E (algebraMap F E a) = ((3 * s : ℤ) : WithTop ℤ) := by
    rw [ord_algebraMap, ← hram, ha, ← WithTop.coe_nsmul, nsmul_eq_mul]
    norm_num
  have hne : algebraMap F E a ≠ 0 := (ord_ne_top_iff E).mp (by rw [haE]; exact WithTop.coe_ne_top)
  let y := x / algebraMap F E a
  have hy : y ∈ lattice E ((n.toNat : ℤ) + 1) := by
    apply (div_mem_lattice_iff E _ _ _ _ haE).mpr
    exact lattice_antitone E (by omega) hx
  have hY := positive_layer F E e hrad n.toNat y hy
  have hxy : x = a • y := by rw [Algebra.smul_def]; exact (mul_div_cancel₀ _ hne).symm
  intro i j
  rw [hxy, map_smul, Matrix.smul_apply, smul_eq_mul, hr, entryDepth_add_three_mul]
  exact mul_mem_lattice F ((mem_lattice F).mpr ha.ge) (hY i j)

include hdeg hres hrad in
/-- Just the last column detects the field filtration. If its entries
are deeper than the field order, applying the inverse would put the
last entry of the last standard vector in the maximal ideal. -/
theorem last_column_mem_iff (r : ℤ) (x : E) :
    x ∈ lattice E r ↔ ∀ i : Fin 3, e x i 2 ∈ lattice F ((r + i.val) / 3) := by
  constructor
  · intro hx i
    simpa [entryDepth] using map_layer F E hdeg hres e hrad r x hx i 2
  · intro hc
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr hx)
    rw [mem_lattice, ← hn, WithTop.coe_le_coe]
    by_contra! hlt
    have hi : x⁻¹ ∈ lattice E (-n) := by
      rw [mem_lattice, ord_inv, ← hn, WithTop.LinearOrderedAddCommGroup.coe_neg]
    have hm := map_layer F E hdeg hres e hrad _ _ hi
    have hbad : (e x⁻¹ * e x) 2 2 ∈ lattice F 1 := by
      rw [Matrix.mul_apply]
      apply sum_mem
      intro j _
      exact lattice_antitone F (show 1 ≤ entryDepth (-n) 2 j + (r + (j.val : ℤ)) / 3 by
        unfold entryDepth
        simp only [Fin.val_two]
        omega) (mul_mem_lattice F (hm 2 j) (hc j))
    rw [← map_mul, inv_mul_cancel₀ hx, map_one, Matrix.one_apply_eq, mem_lattice, ord_one,
      ← WithTop.coe_zero, WithTop.coe_le_coe] at hbad
    omega

include hdeg hres hrad in
/-- The intersection with a matrix layer is exactly the corresponding
field lattice. -/
theorem map_layer_iff (r : ℤ) (x : E) :
    InIwahoriPower F r (e x) ↔ x ∈ lattice E r := by
  refine ⟨fun h => (last_column_mem_iff F E hdeg hres e hrad r x).mpr ?_,
    map_layer F E hdeg hres e hrad r x⟩
  intro i
  simpa [entryDepth] using h i 2

/-- Evaluation of the field action at the last coordinate vector. -/
def lastColumn : E →ₗ[F] (Fin 3 → F) where
  toFun x i := e x i 2
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

include hdeg hres hrad in
theorem lastColumn_bijective : Function.Bijective (lastColumn F E e) := by
  have hinj : Function.Injective (lastColumn F E e) := by
    intro x y he
    by_contra hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp
      ((ord_ne_top_iff E).mpr (sub_ne_zero.mpr hne))
    have h0 : lastColumn F E e (x - y) = 0 := by rw [map_sub, he, sub_self]
    have hx : x - y ∈ lattice E (n + 1) := by
      apply (last_column_mem_iff F E hdeg hres e hrad _ _).mpr
      intro i
      change lastColumn F E e (x - y) i ∈ _
      rw [h0]
      exact zero_mem _
    rw [mem_lattice, ← hn, WithTop.coe_le_coe] at hx
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hdeg, Module.finrank_pi, Fintype.card_fin])).mp hinj⟩

local notation "b₃" => basis F E hdeg hres pi hpi

/-- The columns are the images of the last coordinate vector under
multiplication by the three elements of the reversed power basis. -/
noncomputable def columns : Mat F := Matrix.of fun i j => e (b₃ j) i 2

private theorem columns_repr (x : E) (i : Fin 3) :
    ∑ j, columns F E hdeg hres pi hpi e i j * (b₃).repr x j = e x i 2 := by
  have he := congrArg (fun y : E => e y i 2) ((b₃).sum_repr x)
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at he
  exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans he

theorem columns_intertwine (x : E) :
    columns F E hdeg hres pi hpi e * emb F E hdeg hres pi hpi x =
      e x * columns F E hdeg hres pi hpi e := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [emb_apply, columns_repr, map_mul]
  rfl

private theorem entryDepth_column (i j : Fin 3) :
    entryDepth 0 i j = (2 - (j.val : ℤ) + i.val) / 3 := by
  unfold entryDepth
  omega

include hrad in
theorem columns_mem :
    InIwahoriPower F 0 (columns F E hdeg hres pi hpi e) := by
  intro i j
  have hj : b₃ j ∈ lattice E (2 - (j.val : ℤ)) := by rw [mem_lattice, ord_basis]
  rw [entryDepth_column]
  exact (last_column_mem_iff F E hdeg hres e hrad _ _).mp hj i

include hrad in
/-- A right inverse is obtained by expressing the standard vectors as
last columns, then taking their coordinates in the power basis. The
last-column criterion puts the inverse in the Iwahori order as well. -/
theorem columns_inverse :
    ∃ S : Mat F, InIwahoriPower F 0 S ∧ columns F E hdeg hres pi hpi e * S = 1 := by
  have hs := (lastColumn_bijective F E hdeg hres e hrad).surjective
  choose x hx using fun j : Fin 3 => hs ((1 : Mat F).col j)
  have hj (i j : Fin 3) : e (x j) i 2 = (1 : Mat F) i j := congrFun (hx j) i
  refine ⟨Matrix.of (fun i j => (b₃).repr (x j) i), ?_, ?_⟩
  · intro i j
    have hdepth : x j ∈ lattice E (2 - (j.val : ℤ)) := by
      apply (last_column_mem_iff F E hdeg hres e hrad _ _).mpr
      intro l
      rw [hj, ← entryDepth_column]
      exact IwahoriUnits.one_mem_order F l j
    rw [entryDepth_column]
    exact (mem_lattice_iff F E hdeg hres pi hpi _ _).mp hdepth i
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, columns_repr, hj]

include hrad in
/-- Any radical-compatible embedding of a totally ramified cubic field
is conjugate to its regular representation by a unit of the standard
Iwahori order. -/
theorem exists_conjugator :
    ∃ T : Group3 F, InIwahoriPower F 0 T.val ∧ InIwahoriPower F 0 (T⁻¹).val ∧
      ∀ x : E, T.val * emb F E hdeg hres pi hpi x * (T⁻¹).val = e x := by
  obtain ⟨S, hS, he⟩ := columns_inverse F E hdeg hres pi hpi e hrad
  let T : Group3 F := ⟨columns F E hdeg hres pi hpi e, S, he, mul_eq_one_comm.mp he⟩
  refine ⟨T, columns_mem F E hdeg hres pi hpi e hrad, hS, fun x => ?_⟩
  change columns F E hdeg hres pi hpi e * emb F E hdeg hres pi hpi x * S = _
  rw [columns_intertwine, mul_assoc, he, mul_one]

end GL3LLC.CubicEmbeddingConjugacy
