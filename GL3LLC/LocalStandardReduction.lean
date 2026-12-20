import GL3LLC.LocalStandardZeta
import GL3LLC.GeneralIwahoriFourier

/-!
# Column reduction over the local ring of integers

We work with square matrices over the field and keep the integrality
conditions on their entries. In a matrix with nonzero determinant, a
column of the inverse of minimum coordinate valuation gives a primitive
vector after scaling. Completing this vector to an integral basis clears
the first column. The remaining block has smaller size.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.LocalStandard.Column

open GeneralIwahori

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n k : ℕ}

def Integral (A : Mat F n) : Prop := ∀ i j, 0 ≤ ord F (A i j)

def Level (A : Mat F n) (k : ℕ) : Prop := Integral A ∧ ord F A.det = ↑(k : ℤ)

def Good (A : Mat F n) : Prop := Integral A ∧ ord F A.det = 0

theorem Integral.one : Integral (1 : Mat F n) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem Integral.mul {A B : Mat F n} (hA : Integral A) (hB : Integral B) :
    Integral (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply ord_sum
  intro l _
  rw [ord_mul]
  exact add_nonneg (hA i l) (hB l j)

theorem Integral.lift {A : Mat F n} (hA : Integral A) :
    ∃ B : Matrix (Fin n) (Fin n) (ringOfIntegers F),
      (ringOfIntegers F).subtype.mapMatrix B = A :=
  ⟨Matrix.of fun i j => ⟨A i j, (ord_nonneg_iff_mem_integer F _).mp (hA i j)⟩, rfl⟩

theorem Integral.det {A : Mat F n} (hA : Integral A) : 0 ≤ ord F A.det := by
  obtain ⟨B,rfl⟩ := hA.lift
  rw [← RingHom.map_det, ord_nonneg_iff_mem_integer]
  exact B.det.property

theorem Integral.adjugate {A : Mat F n} (hA : Integral A) : Integral A.adjugate := by
  obtain ⟨B,rfl⟩ := hA.lift
  rw [← RingHom.map_adjugate]
  intro i j
  exact (ord_nonneg_iff_mem_integer F _).mpr (B.adjugate i j).property

theorem Level.det_ne {A : Mat F n} (hA : Level A k) : A.det ≠ 0 :=
  (ord_ne_top_iff F).mp (by rw [hA.2]; exact WithTop.coe_ne_top)

theorem Level.unit {A : Mat F n} (hA : Level A k) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.det_ne)

theorem Good.one : Good (1 : Mat F n) := ⟨Integral.one, by simp⟩

theorem Good.mul {A B : Mat F n} (hA : Good A) (hB : Good B) : Good (A * B) :=
  ⟨hA.1.mul hB.1, by rw [Matrix.det_mul, ord_mul, hA.2, hB.2, zero_add]⟩

theorem Good.inv {A : Mat F n} (hA : Good A) : Good A⁻¹ := by
  constructor
  · intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, ord_mul,
      ord_inv, hA.2, neg_zero, zero_add]
    exact hA.1.adjugate i j
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ord_inv, hA.2, neg_zero]

theorem Level.mul {A B : Mat F n} (hA : Level A k) (hB : Good B) : Level (A * B) k :=
  ⟨hA.1.mul hB.1, by rw [Matrix.det_mul, ord_mul, hA.2, hB.2, add_zero]⟩

/-- A choice of pivot of exact order `j`, independent of the input matrix. -/
def pivot (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (j : ℕ) : F := (exists_ord_eq F j).choose

theorem pivot_ord (j : ℕ) : ord F (pivot F j) = ↑(j : ℤ) :=
  (exists_ord_eq F j).choose_spec

theorem pivot_ne (j : ℕ) : pivot F j ≠ 0 :=
  (ord_ne_top_iff F).mp (by rw [pivot_ord]; exact WithTop.coe_ne_top)

theorem pivot_nonneg (j : ℕ) : 0 ≤ ord F (pivot F j) := by
  rw [pivot_ord]
  exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg _)

/-- Representatives in the integer ring for the finite additive quotient. -/
theorem residue_system (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (j : ℕ) :
    ∃ r : Fin (residueCard F ^ j) → F,
      (∀ i, 0 ≤ ord F (r i)) ∧
      (∀ x : F, 0 ≤ ord F x → ∃ i t, 0 ≤ ord F t ∧ pivot F j * t + x = r i) ∧
      (∀ i i' t, 0 ≤ ord F t → pivot F j * t + r i = r i' → i = i') := by
  let h : (0 : ℤ) ≤ j := Int.natCast_nonneg _
  letI := latticeQuotientFintype F h
  let e := Fintype.equivFinOfCardEq (show Fintype.card (LatticeQuotient F 0 j h) =
      residueCard F ^ j by rw [latticeQuotient_fintype_card]; simp)
  choose r hr using fun i => latticeQuotientMk_surjective F h (e.symm i)
  refine ⟨fun i => r i, fun i => (mem_lattice F).mp (r i).property, ?_, ?_⟩
  · intro x hx
    let y : lattice F 0 := ⟨x, (mem_lattice F).mpr hx⟩
    let i := e (latticeQuotientMk F h y)
    have hi : (r i : F) - x ∈ lattice F j :=
      (latticeQuotientMk_eq_mk_iff F h (x := r i) (y := y)).mp
        ((hr i).trans (e.symm_apply_apply _))
    refine ⟨i, ((r i : F) - x) / pivot F j, ?_, ?_⟩
    · apply (mem_lattice F (n := 0)).mp
      rw [div_mem_lattice_iff F _ _ _ _ (pivot_ord j), add_zero]
      exact hi
    · rw [mul_div_cancel₀ _ (pivot_ne j), sub_add_cancel]
  · intro i i' t ht he
    apply e.symm.injective
    rw [← hr, ← hr, latticeQuotientMk_eq_mk_iff, mem_lattice, ord_sub_swap]
    have he' : (r i' : F) - (r i : F) = pivot F j * t := sub_eq_of_eq_add he.symm
    rw [he', ord_mul, pivot_ord]
    exact le_add_of_nonneg_right ht

section

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Split off the leading column and row. -/
def upper (a : F) (r : Fin n → F) (B : Mat F n) : Mat F (n+1) :=
  Matrix.of (Fin.cases (Fin.cases a r) (fun i => Fin.cases 0 (B i)))

@[simp] theorem upper_zero_zero (a : F) (r : Fin n → F) (B : Mat F n) :
    upper a r B 0 0 = a := rfl

@[simp] theorem upper_zero_succ (a : F) (r : Fin n → F) (B : Mat F n) (j : Fin n) :
    upper a r B 0 j.succ = r j := rfl

@[simp] theorem upper_succ_zero (a : F) (r : Fin n → F) (B : Mat F n) (i : Fin n) :
    upper a r B i.succ 0 = 0 := rfl

@[simp] theorem upper_succ_succ (a : F) (r : Fin n → F) (B : Mat F n) (i j : Fin n) :
    upper a r B i.succ j.succ = B i j := rfl

theorem upper_eq {A : Mat F (n+1)} (h : ∀ i : Fin n, A i.succ 0 = 0) :
    A = upper (A 0 0) (fun j => A 0 j.succ) (A.submatrix Fin.succ Fin.succ) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [h]

theorem det_upper (a : F) (r : Fin n → F) (B : Mat F n) :
    (upper a r B).det = a * B.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]
  exact Or.inl rfl

theorem mul_upper (a d : F) (r s : Fin n → F) (B D : Mat F n) :
    upper a r B * upper d s D =
      upper (a*d) (fun j => a*s j + ∑ i, r i * D i j) (B*D) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

end

theorem integral_upper {a : F} {r : Fin n → F} {B : Mat F n}
    (ha : 0 ≤ ord F a) (hr : ∀ j, 0 ≤ ord F (r j)) (hB : Integral B) :
    Integral (upper a r B) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ha,hr,hB _ _]

theorem good_upper {a : F} {r : Fin n → F} {B : Mat F n}
    (ha : ord F a = 0) (hr : ∀ j, 0 ≤ ord F (r j)) (hB : Good B) :
    Good (upper a r B) :=
  ⟨integral_upper ha.ge hr hB.1, by rw [det_upper, ord_mul, ha, hB.2, zero_add]⟩

/-- Complete a vector having a unit coordinate to a basis over the integers.
After moving that coordinate to the front, the remaining columns can be
taken from the standard basis. -/
theorem complete_column (w : Fin (n+1) → F) (p : Fin (n+1))
    (hw : ∀ i, 0 ≤ ord F (w i)) (hp : w p = 1) :
    ∃ U : Mat F (n+1), Good U ∧ ∀ i, U i 0 = w i := by
  let σ := Equiv.swap 0 p
  let B := upper 1 (fun j : Fin n => w (σ j.succ)) (1 : Mat F n)
  have hB : Good B := good_upper (ord_one F) (fun j => hw _) Good.one
  refine ⟨B.transpose.submatrix σ id, ⟨fun i j => hB.1 j (σ i), ?_⟩, ?_⟩
  · rw [Matrix.det_permute, Matrix.det_transpose, ord_mul, hB.2, add_zero]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  · intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, σ,
      Equiv.swap_apply_self]
    cases j using Fin.cases
    · simp [B, hp]
    · rfl

/-- A primitive integral vector spanning the inverse image of the
first coordinate line gives the first step of triangularization. -/
theorem first_column {A : Mat F (n+1)} (hA : Level A k) :
    ∃ U : Mat F (n+1), Good U ∧ (A*U) 0 0 ≠ 0 ∧ ∀ i : Fin n, (A*U) i.succ 0 = 0 := by
  let v := fun i => A⁻¹ i 0
  have hv (i : Fin (n+1)) : ∑ j, A i j * v j = (1 : Mat F (n+1)) i 0 := by
    rw [← Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_ne), Matrix.mul_apply]
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ (fun i => ord F (v i))
    Finset.univ_nonempty
  have hne : v p ≠ 0 := by
    intro h
    have hz (i) : v i = 0 := by
      apply (ord_eq_top_iff F).mp
      have hi := hp i (Finset.mem_univ i)
      simpa [h] using hi
    simpa [hz] using hv 0
  let w := fun i => v i / v p
  have hw (i) : 0 ≤ ord F (w i) := by
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hne)
    apply (mem_lattice F (n := 0)).mp
    rw [show w i = v i / v p from rfl, div_mem_lattice_iff F _ _ _ _ ha.symm,
      add_zero, mem_lattice, ha]
    exact hp i (Finset.mem_univ _)
  obtain ⟨U,hU,hcol⟩ := complete_column w p hw (div_self hne)
  have he (i) : (A*U) i 0 = (1 : Mat F (n+1)) i 0 / v p := by
    simp_rw [Matrix.mul_apply, hcol, w, ← mul_div_assoc, ← Finset.sum_div, hv]
  refine ⟨U,hU,?_,?_⟩
  · simpa [he] using hne
  · intro i
    simp [he]

/-- In a triangular block form the determinant valuation splits into the
two diagonal block valuations. -/
theorem split_level {a : F} {r : Fin n → F} {B : Mat F n}
    (h : Level (upper a r B) k) :
    ∃ j : Fin (k+1), ord F a = ↑(j.val : ℤ) ∧ Level B (k-j.val) := by
  have ha : 0 ≤ ord F a := h.1 0 0
  have hB : Integral B := fun i j => h.1 i.succ j.succ
  have hd := h.2
  rw [det_upper, ord_mul] at hd
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp
    (show ord F a ≠ ⊤ by intro he; simp [he] at hd)
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp
    (show ord F B.det ≠ ⊤ by intro he; simp [he] at hd)
  have hu' : 0 ≤ u := WithTop.coe_le_coe.mp (hu ▸ ha)
  have hv' : 0 ≤ v := WithTop.coe_le_coe.mp (hv ▸ hB.det)
  rw [← hu, ← hv, ← WithTop.coe_add, WithTop.coe_eq_coe] at hd
  refine ⟨⟨u.toNat,by omega⟩, ?_, hB, ?_⟩
  · exact hu.symm.trans (congrArg WithTop.some (by simp [hu']))
  · exact hv.symm.trans (congrArg WithTop.some (by dsimp; omega))

/-- Normalize the pivot by an integral unit. -/
theorem reduce_first {A : Mat F (n+1)} (hA : Level A k) :
    ∃ (j : Fin (k+1)) (r : Fin n → F) (B : Mat F n) (U : Mat F (n+1)),
      (∀ i, 0 ≤ ord F (r i)) ∧ Level B (k-j.val) ∧ Good U ∧
      A * U = upper (pivot F j.val) r B := by
  obtain ⟨U,hU,ha,hcol⟩ := first_column hA
  let a := (A*U) 0 0
  let B := (A*U).submatrix Fin.succ Fin.succ
  let r := fun j : Fin n => (A*U) 0 j.succ
  have hu : A*U = upper a r B := upper_eq hcol
  have hc : Level (upper a r B) k := hu ▸ hA.mul hU
  obtain ⟨j,hj,hB⟩ := split_level hc
  let d := pivot F j.val / a
  have hd : ord F d = 0 := by
    rw [show d = _ / _ from rfl, ord_div, pivot_ord, hj,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero]
  have hd' : a * d = pivot F j.val := mul_div_cancel₀ _ ha
  refine ⟨j,r,B,U * upper d 0 1,fun i => hc.1 0 i.succ,hB,
    hU.mul (good_upper hd (by simp) Good.one),?_⟩
  rw [← mul_assoc, hu, mul_upper, hd', mul_one]
  simp [Matrix.one_apply]

end

end GL3LLC.Full.LocalStandard.Column
