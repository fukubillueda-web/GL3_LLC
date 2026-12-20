import LanglandsFirstMainLemma.Delta.ResidueFormula
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Fractional Iwahori layers in arbitrary rank

The determinant estimate sums entry depths along permutations. Reduction
to the residue field gives the unit determinant criterion for positive
layers. The trace annihilator is determined by testing one entry at a time.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.GeneralIwahori

section Depth

variable {n : ℕ}

/-- The ceiling of `(r+i-j)/n`, including negative layer indices. -/
def entryDepth (r : ℤ) (i j : Fin n) : ℤ :=
  (r + (i.val : ℤ) - (j.val : ℤ) + (n : ℤ) - 1) / n

theorem entryDepth_le (r : ℤ) (i j : Fin n) (m : ℤ) :
    entryDepth r i j ≤ m ↔ r + (i.val : ℤ) - (j.val : ℤ) ≤ m * (n : ℤ) := by
  have hn : 0 < (n : ℤ) := by have := i.isLt; omega
  rw [entryDepth, Int.ediv_le_iff_le_mul hn]
  omega

theorem le_entryDepth (r : ℤ) (i j : Fin n) (m : ℤ) :
    m ≤ entryDepth r i j ↔ m * (n : ℤ) ≤ r + (i.val : ℤ) - (j.val : ℤ) + (n : ℤ) - 1 := by
  have hn : 0 < (n : ℤ) := by have := i.isLt; omega
  rw [entryDepth, Int.le_ediv_iff_mul_le hn]

theorem entryDepth_min (r : ℤ) (i j : Fin n) :
    r + (i.val : ℤ) - (j.val : ℤ) ≤ entryDepth r i j * (n : ℤ) :=
  (entryDepth_le r i j _).mp le_rfl

theorem entryDepth_max (r : ℤ) (i j : Fin n) :
    entryDepth r i j * (n : ℤ) ≤ r + (i.val : ℤ) - (j.val : ℤ) + (n : ℤ) - 1 :=
  (le_entryDepth r i j _).mp le_rfl

theorem entryDepth_mono {r s : ℤ} (hrs : r ≤ s) (i j : Fin n) :
    entryDepth r i j ≤ entryDepth s i j :=
  (entryDepth_le _ _ _ _).mpr (by have := entryDepth_min s i j; omega)

theorem entryDepth_zero (i j : Fin n) : entryDepth 0 i j = if j < i then 1 else 0 := by
  split <;> apply le_antisymm <;>
    first | (rw [entryDepth_le]; simp; omega) | (rw [le_entryDepth]; simp; omega)

theorem entryDepth_one (i j : Fin n) : entryDepth 1 i j = if j ≤ i then 1 else 0 := by
  split <;> apply le_antisymm <;>
    first | (rw [entryDepth_le]; simp; omega) | (rw [le_entryDepth]; simp; omega)

theorem entryDepth_add_mul (r s : ℤ) (i j : Fin n) :
    entryDepth (r + n*s) i j = s + entryDepth r i j := by
  apply le_antisymm
  · rw [entryDepth_le, add_mul, mul_comm (n : ℤ)]
    have := entryDepth_min r i j
    omega
  rw [le_entryDepth, add_mul, mul_comm (n : ℤ)]
  have := entryDepth_max r i j
  omega

theorem entryDepth_dual (r : ℤ) (i j : Fin n) :
    entryDepth (1-r) i j = 1 - entryDepth r j i := by
  apply le_antisymm
  · rw [entryDepth_le, sub_mul, one_mul]
    have := entryDepth_max r j i
    omega
  rw [le_entryDepth, sub_mul, one_mul]
  have := entryDepth_min r j i
  omega

theorem entryDepth_mul (r s : ℤ) (i k j : Fin n) :
    entryDepth (r+s) i j ≤ entryDepth r i k + entryDepth s k j := by
  rw [entryDepth_le, add_mul]
  have := entryDepth_min r i k
  have := entryDepth_min s k j
  omega

/-- Each permutation in the determinant uses every row and column once. -/
theorem sum_entryDepth [NeZero n] (r : ℤ) (σ : Equiv.Perm (Fin n)) :
    r ≤ ∑ i, entryDepth r (σ i) i := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => entryDepth_min r (σ i) i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => (i.val : ℤ)),
    add_sub_cancel_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, mul_comm _ r] at h
  have hn : 0 < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact (mul_le_mul_iff_left₀ hn).mp h

end Depth

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- The standard fractional Iwahori layer of index `r`. -/
def InIwahoriPower (r : ℤ) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j, X i j ∈ lattice F (entryDepth r i j)

theorem inIwahoriPower_antitone {r s : ℤ} (hrs : r ≤ s)
    {X : Matrix (Fin n) (Fin n) F} (hX : InIwahoriPower F n s X) :
    InIwahoriPower F n r X :=
  fun i j => lattice_antitone F (entryDepth_mono hrs i j) (hX i j)

theorem mul_mem {r s : ℤ} {X Y : Matrix (Fin n) (Fin n) F}
    (hx : InIwahoriPower F n r X) (hy : InIwahoriPower F n s Y) :
    InIwahoriPower F n (r+s) (X * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  apply sum_mem_lattice F
  intro k _
  exact lattice_antitone F (entryDepth_mul r s i k j) (mul_mem_lattice F (hx i k) (hy k j))

theorem trace_mem {r : ℤ} {X : Matrix (Fin n) (Fin n) F}
    (hx : InIwahoriPower F n r X) : X.trace ∈ lattice F ((r + n - 1) / n) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  apply sum_mem_lattice F
  intro i _
  simpa only [entryDepth, add_sub_cancel_right] using hx i i

theorem single_mem {r : ℤ} (i j : Fin n) {x : F} (hx : x ∈ lattice F (entryDepth r i j)) :
    InIwahoriPower F n r (Matrix.single i j x) := by
  intro a b
  rw [Matrix.single_apply]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact hx
  simp

private theorem mem_dual_lattice (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (a : ℤ) (y : F) (h : ∀ x ∈ lattice F a, ψ.character (x * y) = 1) :
    y ∈ lattice F (1 - a) := by
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hy)
  have htriv : AddCharTrivialOnLattice F ψ.character (v + a) := by
    intro x hx
    simpa only [div_mul_cancel₀ _ hy] using
      h (x / y) ((div_mem_lattice_iff F y x v a hv.symm).mpr hx)
  have hle := (ψ.trivialOnLattice_iff (v + a)).mp htriv
  rw [mem_lattice, ← hv, WithTop.coe_le_coe]
  omega

/-- Full annihilator identity at conductor minus one. -/
theorem trace_dual [NeZero n] (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (r : ℤ) (Y : Matrix (Fin n) (Fin n) F) :
    (∀ X, InIwahoriPower F n r X → ψ.character (Matrix.trace (X * Y)) = 1) ↔
      InIwahoriPower F n (1-r) Y := by
  constructor
  · intro h i j
    rw [entryDepth_dual]
    apply mem_dual_lattice F ψ hψ
    intro x hx
    simpa only [Matrix.trace_single_mul, smul_eq_mul] using h _ (single_mem F n j i hx)
  intro hy X hx
  apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simpa only [show r+(1-r)+(n : ℤ)-1 = n by omega, Int.ediv_self hn] using
    trace_mem F n (mul_mem F n hx hy)

private theorem prod_lattice {ι : Type*} (s : Finset ι) (d : ι → ℤ) (x : ι → F)
    (h : ∀ i, x i ∈ lattice F (d i)) : ∏ i ∈ s, x i ∈ lattice F (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_lattice F (h i) ih

/-- The determinant bound holds at every integer layer, even for a singular matrix. -/
theorem det_mem_lattice [NeZero n] {r : ℤ} {X : Matrix (Fin n) (Fin n) F}
    (hX : InIwahoriPower F n r X) : X.det ∈ lattice F r := by
  rw [Matrix.det_apply']
  apply sum_mem_lattice F
  intro σ _
  have h := lattice_antitone F (sum_entryDepth r σ)
    (prod_lattice F _ _ (fun i => X (σ i) i) (fun i => hX (σ i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using h
  simpa [hs] using neg_mem_lattice F h

/-- Multiplication by a scalar of order `s` translates the layer index by
`n*s`. This holds for arbitrary integer shifts. -/
theorem smul_mem_iff (r s : ℤ) (u : F) (hu : ord F u = ↑s)
    (X : Matrix (Fin n) (Fin n) F) :
    InIwahoriPower F n (r + n*s) (u • X) ↔ InIwahoriPower F n r X := by
  have hu0 : u ≠ 0 := (ord_ne_top_iff F).mp (by rw [hu]; exact WithTop.coe_ne_top)
  constructor
  · intro h i j
    have h' := h i j
    rw [entryDepth_add_mul] at h'
    simpa only [Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hu0] using
      (div_mem_lattice_iff F u _ _ _ hu).mpr h'
  intro h i j
  rw [entryDepth_add_mul]
  exact mul_mem_lattice F ((mem_lattice F).mpr hu.ge) (h i j)

theorem uniformizer_pow_smul_mem {r : ℤ} {X : Matrix (Fin n) (Fin n) F}
    (hX : InIwahoriPower F n r X) (a : ℕ) (π : F) (hπ : ord F π = 1) :
    InIwahoriPower F n (r + n * (a : ℤ)) (π ^ a • X) := by
  apply (smul_mem_iff F n r a (π^a) _ X).mpr hX
  rw [ord_pow, hπ]
  simp

/-- For positive layers the integral lift of `1+X` is upper unitriangular
after reduction. Its determinant therefore reduces to one. -/
theorem det_one_add_sub_one_mem {r : ℤ} (hr : 0 < r)
    {X : Matrix (Fin n) (Fin n) F} (hX : InIwahoriPower F n r X) :
    (1+X).det - 1 ∈ lattice F 1 := by
  have h := inIwahoriPower_antitone F n (show 1 ≤ r by omega) hX
  have h0 (i j : Fin n) : X i j ∈ ringOfIntegers F := by
    apply (mem_lattice_zero_iff F).mp
    exact lattice_antitone F (show 0 ≤ entryDepth 1 i j by
      rw [entryDepth_one]; split <;> omega) (h i j)
  let Y : Matrix (Fin n) (Fin n) (ringOfIntegers F) := fun i j => ⟨X i j, h0 i j⟩
  let Z := (residueMap F).mapMatrix Y
  have hz (i j : Fin n) (hji : j ≤ i) : Z i j = 0 := by
    apply (residueMap_eq_zero_iff F (Y i j)).mpr
    simpa only [entryDepth_one, if_pos hji] using h i j
  have ht : (1 + Z).BlockTriangular id := by
    intro i j hji
    change j < i at hji
    rw [Matrix.add_apply, Matrix.one_apply_ne hji.ne', hz i j hji.le, add_zero]
  have hd : residueMap F (1 + Y).det = residueMap F 1 := by
    rw [RingHom.map_det, map_add, map_one, map_one, Matrix.det_of_upperTriangular ht]
    exact Finset.prod_eq_one fun i _ => by
      rw [Matrix.add_apply, Matrix.one_apply_eq, hz i i le_rfl, add_zero]
  have hc : (((1 + Y).det : ringOfIntegers F) : F) = (1 + X).det := by
    change (ringOfIntegers F).subtype (1 + Y).det = _
    rw [RingHom.map_det, map_add, map_one]
    rfl
  rw [← hc]
  exact (residueMap_eq_residueMap_iff F _ _).mp hd

theorem ord_det_one_add_eq_zero {r : ℤ} (hr : 0 < r)
    {X : Matrix (Fin n) (Fin n) F} (hX : InIwahoriPower F n r X) :
    ord F (1 + X).det = 0 := by
  have hdiff : (0 : WithTop ℤ) < ord F ((1 + X).det - 1) :=
    lt_of_lt_of_le (by norm_num : (0 : WithTop ℤ) < (1 : ℤ))
      (det_one_add_sub_one_mem F n hr hX)
  have hne : ord F ((1 + X).det - 1) ≠ ord F 1 := by
    simpa only [ord_one] using ne_of_gt hdiff
  simpa only [sub_add_cancel, ord_one, min_eq_right hdiff.le] using ord_add_eq_min F hne

theorem det_one_add_ne_zero {r : ℤ} (hr : 0 < r)
    {X : Matrix (Fin n) (Fin n) F} (hX : InIwahoriPower F n r X) :
    (1 + X).det ≠ 0 :=
  (ord_ne_top_iff F).mp (by rw [ord_det_one_add_eq_zero F n hr hX]; simp)

theorem isUnit_one_add {r : ℤ} (hr : 0 < r)
    {X : Matrix (Fin n) (Fin n) F} (hX : InIwahoriPower F n r X) :
    IsUnit (1 + X) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_one_add_ne_zero F n hr hX))

section Units

theorem add_mem {r : ℤ} {X Y : Matrix (Fin n) (Fin n) F}
    (hX : InIwahoriPower F n r X) (hY : InIwahoriPower F n r Y) :
    InIwahoriPower F n r (X + Y) :=
  fun i j => add_mem_lattice F (hX i j) (hY i j)

theorem sub_mem {r : ℤ} {X Y : Matrix (Fin n) (Fin n) F}
    (hX : InIwahoriPower F n r X) (hY : InIwahoriPower F n r Y) :
    InIwahoriPower F n r (X - Y) :=
  fun i j => sub_mem_lattice F (hX i j) (hY i j)

theorem neg_mem {r : ℤ} {X : Matrix (Fin n) (Fin n) F} (hX : InIwahoriPower F n r X) :
    InIwahoriPower F n r (-X) :=
  fun i j => neg_mem_lattice F (hX i j)

theorem one_mem_order : InIwahoriPower F n 0 1 := by
  intro i j
  rw [Matrix.one_apply]
  split
  · rename_i h
    subst j
    simp [entryDepth_zero]
  simp

/-- Every matrix has a finite lower depth bound, even when some entries vanish. -/
theorem exists_layer (X : Matrix (Fin n) (Fin n) F) :
    ∃ b : ℕ, InIwahoriPower F n (-(b : ℤ)) X := by
  have h (p : Fin n × Fin n) : ∃ b : ℕ,
      X p.1 p.2 ∈ lattice F (entryDepth (-(b : ℤ)) p.1 p.2) := by
    by_cases hx : X p.1 p.2 = 0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hx)
    refine ⟨((p.1.val : ℤ) - v*n).toNat, ?_⟩
    rw [mem_lattice, ← hv, WithTop.coe_le_coe, entryDepth_le]
    omega
  choose f hf using h
  obtain ⟨b, hb⟩ := Finite.bddAbove_range f
  refine ⟨b, fun i j => ?_⟩
  have hij : f (i,j) ≤ b := hb (Set.mem_range_self _)
  exact lattice_antitone F (entryDepth_mono (by omega : -(b : ℤ) ≤ -(f (i,j) : ℤ)) i j)
    (hf (i,j))

theorem order_of_sub_one {r : ℤ} (hr : 0 < r) {X : Matrix (Fin n) (Fin n) F}
    (hX : InIwahoriPower F n r (X - 1)) : InIwahoriPower F n 0 X := by
  simpa only [sub_add_cancel] using
    add_mem F n (inIwahoriPower_antitone F n hr.le hX) (one_mem_order F n)

theorem mul_sub_one_mem {r : ℤ} (hr : 0 < r) {X Y : Matrix (Fin n) (Fin n) F}
    (hX : InIwahoriPower F n r (X - 1)) (hY : InIwahoriPower F n r (Y - 1)) :
    InIwahoriPower F n r (X * Y - 1) := by
  have h := mul_mem F n (order_of_sub_one F n hr hX) hY
  rw [zero_add, mul_sub, mul_one] at h
  simpa only [sub_add_sub_cancel] using add_mem F n h hX

/-- Iterating `g⁻¹ - 1 = -g⁻¹(g-1)` improves any negative depth bound
for the inverse, and then gives the full positive depth bound. -/
theorem inv_sub_one_mem {r : ℤ} (hr : 0 < r) {g : Matrix.GeneralLinearGroup (Fin n) F}
    (hg : InIwahoriPower F n r (g.val - 1)) :
    InIwahoriPower F n r ((g⁻¹).val - 1) := by
  have step {d : ℤ} (hd : InIwahoriPower F n d (g⁻¹).val) :
      InIwahoriPower F n (d+r) ((g⁻¹).val - 1) := by
    have h := neg_mem F n (mul_mem F n hd hg)
    rwa [mul_sub, Units.inv_mul, mul_one, neg_sub] at h
  have hint : InIwahoriPower F n 0 (g⁻¹).val := by
    obtain ⟨b, hb⟩ := exists_layer F n (g⁻¹).val
    induction b with
    | zero => simpa using hb
    | succ b ih =>
      apply ih
      have h := inIwahoriPower_antitone F n (show -(b : ℤ) ≤ -((b + 1 : ℕ) : ℤ) + r by omega)
        (step hb)
      simpa only [sub_add_cancel] using
        add_mem F n h (inIwahoriPower_antitone F n (by omega) (one_mem_order F n))
  simpa only [zero_add] using step hint

/-- The subgroup of matrices congruent to the identity in a positive layer. -/
def U (r : ℤ) (hr : 0 < r) : Subgroup (Matrix.GeneralLinearGroup (Fin n) F) where
  carrier := {g | InIwahoriPower F n r (g.val - 1)}
  one_mem' := by
    change InIwahoriPower F n r (1 - 1)
    rw [sub_self]
    intro i j
    simp
  mul_mem' := fun hg hu => mul_sub_one_mem F n hr hg hu
  inv_mem' := fun hg => inv_sub_one_mem F n hr hg

theorem mem_U (r : ℤ) (hr : 0 < r) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ U F n r hr ↔ InIwahoriPower F n r (g.val - 1) := Iff.rfl

theorem U_antitone {r s : ℤ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) :
    U F n s hs ≤ U F n r hr :=
  fun _ hg => inIwahoriPower_antitone F n hrs hg

theorem ord_det_of_mem_U {r : ℤ} {hr : 0 < r} {g : Matrix.GeneralLinearGroup (Fin n) F}
    (hg : g ∈ U F n r hr) : ord F g.val.det = 0 := by
  simpa only [add_sub_cancel] using
    ord_det_one_add_eq_zero F n hr ((mem_U F n r hr g).mp hg)

noncomputable def oneAdd (r : ℤ) (hr : 0 < r) (X : Matrix (Fin n) (Fin n) F)
    (hX : InIwahoriPower F n r X) : Matrix.GeneralLinearGroup (Fin n) F :=
  (isUnit_one_add F n hr hX).unit

@[simp] theorem oneAdd_val (r : ℤ) (hr : 0 < r) (X : Matrix (Fin n) (Fin n) F)
    (hX : InIwahoriPower F n r X) : (oneAdd F n r hr X hX).val = 1 + X := rfl

@[simp] theorem oneAdd_mem (r : ℤ) (hr : 0 < r) (X : Matrix (Fin n) (Fin n) F)
    (hX : InIwahoriPower F n r X) : oneAdd F n r hr X hX ∈ U F n r hr := by
  rwa [mem_U, oneAdd_val, add_sub_cancel_left]

/-- Translation by the identity parametrizes the full subgroup. -/
noncomputable def oneAddEquiv (r : ℤ) (hr : 0 < r) :
    {X : Matrix (Fin n) (Fin n) F // InIwahoriPower F n r X} ≃ U F n r hr where
  toFun X := ⟨oneAdd F n r hr X.val X.property, oneAdd_mem F n r hr _ _⟩
  invFun g := ⟨g.val.val - 1, g.property⟩
  left_inv X := Subtype.ext (add_sub_cancel_left 1 X.val)
  right_inv _ := Subtype.ext (Units.ext (add_sub_cancel _ _))

end Units


/-- In the standard descending chain the last entry acquires positive
depth first. The chain is indexed so that level zero is the full
integral lattice. -/
def chain (b : ℤ) : Set (Fin n → F) :=
  {v | ∀ i, v i ∈ lattice F ((b + (i.val : ℤ)) / n)}

theorem maps_chain_iff (r : ℤ) (X : Matrix (Fin n) (Fin n) F) :
    (∀ b : ℤ, Set.MapsTo X.mulVec (chain F n b) (chain F n (b+r))) ↔
      InIwahoriPower F n r X := by
  constructor
  · intro h i j
    let b := (n : ℤ) - 1 - j.val
    have hv : Pi.single j (1 : F) ∈ chain F n b := by
      intro l
      rw [Pi.single_apply]
      split
      · rename_i e
        subst l
        have hb : (b + j.val) / n = 0 :=
          Int.ediv_eq_zero_of_lt (by unfold b; omega) (by unfold b; omega)
        simp [hb]
      simp
    have hx := h b hv i
    rw [Matrix.mulVec_single_one, show b+r+i.val = r+i.val-j.val+n-1 by unfold b; ring] at hx
    exact hx
  intro hx b v hv i
  change (∑ j, X i j * v j) ∈ lattice F ((b+r+i.val) / n)
  apply sum_mem_lattice F
  intro j _
  have hn : 0 < (n : ℤ) := by have := j.isLt; omega
  have he := entryDepth_min r i j
  have hf := (Int.ediv_le_iff_le_mul hn).mp (le_refl ((b+j.val)/(n:ℤ)))
  apply lattice_antitone F _ (mul_mem_lattice F (hx i j) (hv j))
  rw [Int.ediv_le_iff_le_mul hn, add_mul]
  omega

/-- A shift of the entire lattice chain is precisely a pair of opposite
layer bounds on the matrix and its inverse. -/
theorem shift_iff (r : ℤ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    (∀ b : ℤ, g.val.mulVec '' chain F n b = chain F n (b+r)) ↔
      InIwahoriPower F n r g.val ∧ InIwahoriPower F n (-r) (g⁻¹).val := by
  rw [← maps_chain_iff, ← maps_chain_iff]
  constructor
  · intro h
    constructor
    · intro b v hv
      rw [← h b]
      exact ⟨v, hv, rfl⟩
    intro b v hv
    have hh := h (b + -r)
    rw [neg_add_cancel_right] at hh
    rw [← hh] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rintro ⟨hg, hi⟩ b
  apply Set.Subset.antisymm (hg b).image_subset
  intro v hv
  refine ⟨(g⁻¹).val.mulVec v, ?_, by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩
  simpa only [add_neg_cancel_right] using hi (b+r) hv

theorem ord_det_shift [NeZero n] (r : ℤ) (g : Matrix.GeneralLinearGroup (Fin n) F)
    (hg : InIwahoriPower F n r g.val) (hi : InIwahoriPower F n (-r) (g⁻¹).val) :
    ord F g.val.det = ↑r := by
  have h := det_mem_lattice F n hg
  have h' := det_mem_lattice F n hi
  rw [mem_lattice] at h h'
  change (r : WithTop ℤ) ≤ ord F (Matrix.GeneralLinearGroup.det g : F) at h
  change ((-r : ℤ) : WithTop ℤ) ≤ ord F (Matrix.GeneralLinearGroup.det g⁻¹ : F) at h'
  rw [map_inv, Units.val_inv_eq_inv_val, ord_inv, ord_coe_eq_unitOrder,
    ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_le_coe, neg_le_neg_iff] at h'
  change ord F (Matrix.GeneralLinearGroup.det g : F) = _
  exact le_antisymm (by rw [ord_coe_eq_unitOrder]; exact WithTop.coe_le_coe.mpr h') h

/-- The support of the translated Fourier transform of a layer is a
single coset when the translating matrix shifts the chain by `-m`. -/
theorem shifted_layer_iff (m N : ℤ) (hmN : N ≤ m) (β : Matrix.GeneralLinearGroup (Fin n) F)
    (hβ : InIwahoriPower F n (-m) β.val) (hi : InIwahoriPower F n m (β⁻¹).val)
    (Y : Matrix (Fin n) (Fin n) F) :
    InIwahoriPower F n (1-N) (Y-β.val) ↔
      ∃ g ∈ U F n (m+1-N) (by omega), Y = β.val * g.val := by
  constructor
  · intro h
    have hx := mul_mem F n hi h
    rw [show m+(1-N) = m+1-N by omega] at hx
    exact ⟨oneAdd F n (m+1-N) (by omega) _ hx, oneAdd_mem F n _ _ _ hx,
      by rw [oneAdd_val, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel]⟩
  rintro ⟨g, hg, rfl⟩
  rw [mem_U] at hg
  simpa only [show -m+(m+1-N) = 1-N by omega, mul_sub, mul_one] using mul_mem F n hβ hg

theorem shifted_det_order [NeZero n] (m N : ℤ) (hmN : N ≤ m)
    (β : Matrix.GeneralLinearGroup (Fin n) F)
    (hβ : InIwahoriPower F n (-m) β.val) (hi : InIwahoriPower F n m (β⁻¹).val)
    (Y : Matrix (Fin n) (Fin n) F) (hY : InIwahoriPower F n (1-N) (Y-β.val)) :
    ord F Y.det = ↑(-m) := by
  obtain ⟨g, hg, rfl⟩ := (shifted_layer_iff F n m N hmN β hβ hi Y).mp hY
  rw [Matrix.det_mul, ord_mul, ord_det_of_mem_U F n hg, add_zero]
  exact ord_det_shift F n (-m) β hβ (by rwa [neg_neg])

end GL3LLC.GeneralIwahori
