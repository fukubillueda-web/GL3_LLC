import GL3LLC.IwahoriIndex

/-!
# Affine Bruhat decomposition for the standard Iwahori in GL₃

A pivot of minimum weighted valuation allows all other entries in its row
and column to be cleared by matrices in the first positive unit layer.
These operations preserve every row and column already isolated. Minimizing
the number of unfinished columns gives a monomial matrix.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits

noncomputable section

variable {F : Type} [Field F]

/-- A monomial matrix acts on the three coordinate lines by permutation. -/
def IsMonomial (g : Group3 F) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Fˣ), ∀ i j,
    g.val i j = if i = σ j then (u j : F) else 0

namespace Elimination

private def Isolated (g : Group3 F) (j : Fin 3) : Prop :=
  ∃ i, g.val i j ≠ 0 ∧
    (∀ x, x ≠ i → g.val x j = 0) ∧ ∀ y, y ≠ j → g.val i y = 0

open scoped Classical in
private def unfinished (g : Group3 F) : Finset (Fin 3) :=
  Finset.univ.filter fun j => ¬ Isolated g j

private theorem mem_unfinished (g : Group3 F) (j : Fin 3) :
    j ∈ unfinished g ↔ ¬ Isolated g j := by simp [unfinished]

private theorem finished (g : Group3 F) (h : ∀ j, Isolated g j) : IsMonomial g := by
  unfold Isolated at h
  choose σ hσ hc hr using h
  have hi : Function.Injective σ := by
    intro j k hjk
    by_contra hne
    exact hσ j (hjk.symm ▸ hr k j hne)
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),
    fun j => Units.mk0 _ (hσ j), ?_⟩
  intro i j
  change g.val i j = if i = σ j then g.val (σ j) j else 0
  split
  · rename_i he
    rw [he]
  · exact hc j i ‹_›

private theorem nonzero_column (g : Group3 F) (j : Fin 3) :
    ∃ i, g.val i j ≠ 0 := by
  by_contra! h
  have he := congrArg (fun X : Mat F => X j j) g.inv_mul
  simp [Matrix.mul_apply, h] at he

/-- A nonzero entry in the row of an unfinished pivot cannot belong to
an already isolated column. -/
private theorem unfinished_row (g : Group3 F) (r c : Fin 3)
    (hc : c ∈ unfinished g) (hp : g.val r c ≠ 0)
    (j : Fin 3) (hj : g.val r j ≠ 0) : j ∈ unfinished g := by
  rw [mem_unfinished]
  rintro ⟨i,_,hcol,hrow⟩
  have he : r = i := by_contra (fun h => hj (hcol r h))
  subst i
  have he : c = j := by_contra (fun h => hp (hrow c h))
  subst j
  exact (mem_unfinished g c).mp hc ⟨r,hp,hcol,hrow⟩

/-- The elementary column and row matrices used for subtraction. -/
private def column (r : Fin 3) (x : Fin 3 → F) : Mat F :=
  Matrix.of fun i j => if j = r then x i else 0

private def row (c : Fin 3) (y : Fin 3 → F) : Mat F :=
  Matrix.of fun i j => if i = c then y j else 0

private theorem clear_entries (A : Mat F) (r c : Fin 3)
    (x y : Fin 3 → F) (i j : Fin 3) :
    ((1 - column r x) * A * (1 - row c y)) i j =
      (A i j - x i * A r j) - (A i c - x i * A r c) * y j := by
  have hcol (j : Fin 3) : (column r x * A) i j = x i * A r j := by
    simp [Matrix.mul_apply, column, ite_mul]
  have hrow (M : Mat F) : (M * row c y) i j = M i c * y j := by
    simp [Matrix.mul_apply, row, mul_ite]
  rw [mul_sub, mul_one, Matrix.sub_apply, hrow,
    sub_mul, one_mul, Matrix.sub_apply, Matrix.sub_apply, hcol, hcol]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Select the shallowest entry among the remaining columns. The row
and column offsets in the weight give the strict inequality required
below the diagonal in either elimination matrix. -/
private theorem pivot (g : Group3 F) (h : (unfinished g).Nonempty) :
    ∃ r c, c ∈ unfinished g ∧ g.val r c ≠ 0 ∧
      (∀ i, i ≠ r → g.val i c / g.val r c ∈ lattice F (entryDepth 1 i r)) ∧
      (∀ j, j ≠ c → g.val r j / g.val r c ∈ lattice F (entryDepth 1 c j)) := by
  classical
  let S := Finset.univ.filter fun p : Fin 3 × Fin 3 =>
    p.2 ∈ unfinished g ∧ g.val p.1 p.2 ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨j,hj⟩ := h
    obtain ⟨i,hi⟩ := nonzero_column g j
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hi⟩⟩
  let d (i j : Fin 3) : ℤ := (ord F (g.val i j)).untopD 0
  let weight (p : Fin 3 × Fin 3) : ℤ :=
    3 * d p.1 p.2 - p.1.val + p.2.val
  obtain ⟨⟨r,c⟩,hp,hmin⟩ := S.exists_min_image weight hS
  obtain ⟨hc,hp⟩ : c ∈ unfinished g ∧ g.val r c ≠ 0 := (Finset.mem_filter.mp hp).2
  have hd (i j : Fin 3) (hx : g.val i j ≠ 0) : ord F (g.val i j) = (d i j : WithTop ℤ) := by
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hx)
    unfold d
    rw [← ht, WithTop.untopD_coe]
  have hm (i j : Fin 3) (hj : j ∈ unfinished g) (hx : g.val i j ≠ 0) :
      3 * d r c - r.val + c.val ≤ 3 * d i j - i.val + j.val :=
    hmin (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hx⟩)
  refine ⟨r,c,hc,hp,?_,?_⟩
  · intro i hi
    by_cases hx : g.val i c = 0
    · simp [hx]
    have := hm i c hc hx
    rw [div_mem_lattice_iff F _ _ _ _ (hd r c hp),mem_lattice,hd i c hx,WithTop.coe_le_coe]
    unfold entryDepth
    omega
  · intro j hj
    by_cases hx : g.val r j = 0
    · simp [hx]
    have := hm r j (unfinished_row g r c hc hp j hx) hx
    rw [div_mem_lattice_iff F _ _ _ _ (hd r c hp),mem_lattice,hd r j hx,WithTop.coe_le_coe]
    unfold entryDepth
    omega

/-- Clearing the pivot reduces the set of unfinished columns strictly. -/
private theorem step (g : Group3 F) (h : (unfinished g).Nonempty) :
    ∃ a ∈ U F 1 (by decide), ∃ b ∈ U F 1 (by decide),
      unfinished (a*g*b) ⊂ unfinished g := by
  obtain ⟨r,c,hc,hp,hx,hy⟩ := pivot g h
  let x (i : Fin 3) := if i = r then 0 else g.val i c / g.val r c
  let y (j : Fin 3) := if j = c then 0 else g.val r j / g.val r c
  have hC : InIwahoriPower F 1 (column r x) := by
    intro i j
    by_cases hj : j = r
    · subst j
      by_cases hi : i = r
      · simp [column,x,hi]
      · simpa only [column,Matrix.of_apply,if_true,x,if_neg hi] using hx i hi
    · simp [column,hj]
  have hR : InIwahoriPower F 1 (row c y) := by
    intro i j
    by_cases hi : i = c
    · subst i
      by_cases hj : j = c
      · simp [row,y,hj]
      · simpa only [row,Matrix.of_apply,if_true,y,if_neg hj] using hy j hj
    · simp [row,hi]
  let a := oneAdd F 1 (by decide) _ (IwahoriUnits.neg_mem F hC)
  let b := oneAdd F 1 (by decide) _ (IwahoriUnits.neg_mem F hR)
  have he (i j : Fin 3) :
      (a*g*b).val i j =
        (g.val i j - x i * g.val r j) - (g.val i c - x i * g.val r c) * y j := by
    rw [Units.val_mul, Units.val_mul]
    simp only [a,b,oneAdd_val,← sub_eq_add_neg]
    exact clear_entries _ r c x y i j
  have hp' : Isolated (a*g*b) c := by
    refine ⟨r,?_,?_,?_⟩
    · simpa [he,x,y] using hp
    · intro i hi
      simp [he,x,y,hi,div_mul_cancel₀ _ hp]
    · intro j hj
      simp [he,x,y,hj,mul_div_cancel₀ _ hp]
  have hkeep (j : Fin 3) (hj : Isolated g j) : Isolated (a*g*b) j := by
    have hrj : g.val r j = 0 := by
      by_contra h'
      exact (mem_unfinished g j).mp (unfinished_row g r c hc hp j h') hj
    have hcj : c ≠ j := by
      intro heq
      exact (mem_unfinished g c).mp hc (heq.symm ▸ hj)
    obtain ⟨i,hij,hcol,hrow⟩ := hj
    have hic := hrow c hcj
    have hxi : x i = 0 := by simp [x,hic]
    have hyj : y j = 0 := by simp [y,hrj]
    refine ⟨i,?_,?_,?_⟩
    · simpa [he,hxi,hyj] using hij
    · intro k hk
      simp [he,hrj,hyj,hcol k hk]
    · intro l hl
      simp [he,hic,hxi,hrow l hl]
  refine ⟨a,oneAdd_mem F _ _ _ _,b,oneAdd_mem F _ _ _ _,?_⟩
  have hsub : unfinished (a*g*b) ⊆ unfinished g := by
    intro j hj
    rw [mem_unfinished] at hj ⊢
    exact mt (hkeep j) hj
  exact (Finset.ssubset_iff_of_subset hsub).mpr
    ⟨c,hc,fun h' => (mem_unfinished _ c).mp h' hp'⟩

end Elimination

open Elimination

/-- The elimination matrices can both be chosen in the first positive
Iwahori layer. -/
theorem bruhat_U (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (g : Group3 F) :
    ∃ a ∈ U F 1 (by decide), ∃ b ∈ U F 1 (by decide), IsMonomial (a*g*b) := by
  classical
  let H := U F 1 (by decide)
  let p (n : ℕ) := ∃ a ∈ H, ∃ b ∈ H, (unfinished (a*g*b)).card = n
  have hp : ∃ n, p n := ⟨_,1,H.one_mem,1,H.one_mem,rfl⟩
  obtain ⟨a,ha,b,hb,hmin⟩ := Nat.find_spec hp
  refine ⟨a,ha,b,hb,finished _ ?_⟩
  intro j
  by_contra hj
  obtain ⟨a',ha',b',hb',hlt⟩ := step (a*g*b) ⟨j, (mem_unfinished _ _).mpr hj⟩
  have hle : Nat.find hp ≤ (unfinished (a'*(a*g*b)*b')).card := by
    apply Nat.find_min' hp
    exact ⟨a'*a,H.mul_mem ha' ha,b*b',H.mul_mem hb hb',by simp only [mul_assoc]⟩
  exact (not_lt_of_ge hle) (hmin ▸ Finset.card_lt_card hlt)

/-- Affine Bruhat decomposition with arbitrary nonzero column multipliers. -/
theorem bruhat (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (g : Group3 F) :
    ∃ a ∈ I F, ∃ b ∈ I F, IsMonomial (a*g*b) := by
  obtain ⟨a,ha,b,hb,hm⟩ := bruhat_U F g
  exact ⟨a,U_le_I F _ _ ha,b,U_le_I F _ _ hb,hm⟩

end
end GL3LLC.IwahoriNormalizer
