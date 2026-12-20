import GL3LLC.LocalStandardGamma
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Three local calculations with determinant shells

Multiplication by a linear Euler polynomial is a first difference of
coefficient sequences. This implements the fractional-ideal argument
without evaluating any rational function at a pole. In particular, a
geometric tail detects a pole and a product of geometric series detects
all its poles, including their multiplicities.
-/

open Filter

namespace GL3LLC.Full.LocalStandard

noncomputable section

abbrev Series := ℕ → ℂ

/-- Multiply by `1 - a X`. -/
def diff (a : ℂ) (u : Series) : Series
  | 0 => u 0
  | k+1 => u (k+1) - a * u k

/-- Divide by `1 - a X`, or sum the contributions of one valuation. -/
def geometric (a : ℂ) (u : Series) : Series
  | 0 => u 0
  | k+1 => u (k+1) + a * geometric a u k

theorem geometric_sum (a : ℂ) (u : Series) (k : ℕ) :
    geometric a u k = ∑ j ∈ Finset.range (k+1), a ^ j * u (k-j) := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    rw [geometric, ih, Finset.mul_sum, Finset.sum_range_succ' _ (k+1)]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_mul, pow_succ']
    rw [add_comm]
    simp_rw [mul_assoc]

theorem diff_geometric (a : ℂ) (u : Series) : diff a (geometric a u) = u := by
  funext n
  cases n <;> simp [diff, geometric]

theorem geometric_diff (a : ℂ) (u : Series) : geometric a (diff a u) = u := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [geometric, ih, diff, sub_add_cancel]

theorem diff_comm (a b : ℂ) (u : Series) :
    diff a (diff b u) = diff b (diff a u) := by
  funext n
  match n with
  | 0 => rfl
  | 1 => simp [diff]; ring
  | k+2 => simp [diff]; ring

theorem geometric_comm (a b : ℂ) (u : Series) :
    geometric a (geometric b u) = geometric b (geometric a u) := by
  have hinj (z : ℂ) : Function.Injective (diff z) :=
    Function.LeftInverse.injective (geometric_diff z)
  apply hinj b
  apply hinj a
  rw [diff_comm a b, diff_geometric, diff_geometric, diff_geometric, diff_geometric]

def rows (r : List ℂ) : Series := r.foldr geometric (fun n => if n = 0 then 1 else 0)

theorem rows_perm {r t : List ℂ} (h : r.Perm t) : rows r = rows t := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (geometric a) ih
  | swap a b l => exact geometric_comm _ _ _
  | trans _ _ h k => exact h.trans k

def clear (r : List ℂ) (u : Series) : Series :=
  r.foldl (fun v a => diff a v) u

theorem clear_rows (r t : List ℂ) : clear r (rows (r ++ t)) = rows t := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change clear r (diff a (geometric a (rows (r ++ t)))) = _
    rw [diff_geometric, ih]

def FiniteTail (u : Series) : Prop := ∀ᶠ n in atTop, u n = 0

theorem FiniteTail.diff {u : Series} (h : FiniteTail u) (a : ℂ) :
    FiniteTail (diff a u) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N+1, ?_⟩
  rintro (_|n) hn
  · omega
  · simp [LocalStandard.diff, hN n (by omega), hN (n+1) (by omega)]

theorem FiniteTail.clear {u : Series} (h : FiniteTail u) (l : List ℂ) :
    FiniteTail (clear l u) := by
  induction l generalizing u with
  | nil => exact h
  | cons a l ih => exact ih (h.diff a)

theorem rows_single (a : ℂ) (n : ℕ) : rows [a] n = a ^ n := by
  induction n with
  | zero => simp [rows, geometric]
  | succ n ih =>
    change geometric a _ _ = _
    rw [geometric, ← show rows [a] n = geometric a _ n from rfl, ih, pow_succ']
    simp

/-- The positive-degree coefficients of a Laurent polynomial eventually vanish. -/
def InZetaIdeal (R : Multiset ℂ) (u : Series) : Prop :=
  ∀ l : List ℂ, (l : Multiset ℂ) = R → FiniteTail (clear l u)

theorem rows_lower_bound {D : Multiset ℂ} {r : List ℂ} (h : D ≤ (r : Multiset ℂ))
    (hne : 0 ∉ r) (hZ : InZetaIdeal D (rows r)) : D = (r : Multiset ℂ) := by
  obtain ⟨m, hm⟩ := exists_add_of_le h
  by_contra he
  have hm' : m ≠ 0 := by
    intro h0
    exact he (by rw [hm, h0,add_zero])
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hm'
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem ha
  have hperm : r.Perm (D.toList ++ (t.toList ++ [a])) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add, ← Multiset.coe_add, D.coe_toList, t.coe_toList,hm]
    rw [Multiset.coe_singleton,← Multiset.singleton_add]
    ac_rfl
  have ha' : a ≠ 0 := by
    rintro rfl
    exact hne (hperm.mem_iff.mpr (by simp))
  have hz := hZ D.toList D.coe_toList
  rw [rows_perm hperm,clear_rows] at hz
  have hz' := hz.clear t.toList
  rw [clear_rows] at hz'
  obtain ⟨n,hn⟩ := hz'.exists
  exact pow_ne_zero n ha' ((rows_single a n).symm.trans hn)

/-- After clearing a list of linear factors, a nonzero geometric tail
persists unless one of their reciprocal roots was its ratio. -/
theorem geometric_tail_pole {D : Multiset ℂ} {u : Series} {r c : ℂ}
    (hZ : InZetaIdeal D u) (hr : r ≠ 0) (hc : c ≠ 0)
    (hu : ∀ᶠ n in atTop, u n = c * r ^ n) : r ∈ D := by
  suffices ∀ l : List ℂ, ∀ v : Series, ∀ d : ℂ, d ≠ 0 →
      (∀ᶠ n in atTop, v n = d * r ^ n) → FiniteTail (clear l v) → r ∈ l by
    exact Multiset.mem_toList.mp (this _ _ _ hc hu (hZ D.toList D.coe_toList))
  intro l
  induction l with
  | nil =>
    intro v d hd hv hfin
    obtain ⟨n,h₁,h₂⟩ := (hv.and (show ∀ᶠ n in atTop, v n = 0 from hfin)).exists
    exact (mul_ne_zero hd (pow_ne_zero n hr) (h₁.symm.trans h₂)).elim
  | cons a l ih =>
    intro v d hd hv hfin
    by_cases he : r = a
    · exact List.mem_cons.mpr (.inl he)
    refine List.mem_cons.mpr (.inr (ih (diff a v) (d * (r-a) / r)
      (div_ne_zero (mul_ne_zero hd (sub_ne_zero.mpr he)) hr) ?_ hfin))
    obtain ⟨N,hN⟩ := eventually_atTop.1 hv
    refine eventually_atTop.2 ⟨N+1, ?_⟩
    rintro (_|n) hn
    · omega
    · rw [diff, hN n (by omega), hN (n+1) (by omega), pow_succ]
      field_simp

/-- A polynomial Cartan-shell bound is summable in the open disk. -/
theorem summable_polynomial {b : ℕ} {u : ℕ → ℝ} {C : ℝ}
    (h0 : ∀ k, 0 ≤ u k) (hm : ∀ k, u k ≤ C * ((k : ℝ) + 1) ^ b)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun k => u k * r ^ k) := by
  by_cases hz : r = 0
  · subst r
    exact summable_of_ne_finset_zero (s := {0}) fun n hn =>
      by rw [zero_pow (by simpa using hn), mul_zero]
  have ht := (summable_pow_mul_geometric_of_norm_lt_one b
    (r := r) (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])).comp_injective
      (fun i j he => Nat.succ.inj he : Function.Injective Nat.succ)
  apply (ht.mul_left (C / r)).of_nonneg_of_le (fun k => mul_nonneg (h0 k) (pow_nonneg hr _))
  intro k
  refine (mul_le_mul_of_nonneg_right (hm k) (pow_nonneg hr k)).trans_eq ?_
  simp only [Function.comp_apply, Nat.cast_succ, pow_succ r]
  field_simp

/-- Column Hermite forms for lattices in the standard lattice of
colength `k`. The first pivot has valuation `j`, with one residue class
modulo that pivot above each of the remaining columns. -/
def Hermite (q : ℕ) : ℕ → ℕ → Type
  | 0, k => Fin (if k = 0 then 1 else 0)
  | b+1, k => Σ j : Fin (k+1), (Fin b → Fin (q ^ j.val)) × Hermite q b (k-j.val)

instance hermiteFintype (q b k : ℕ) : Fintype (Hermite q b k) := by
  induction b generalizing k with
  | zero => rw [Hermite]; infer_instance
  | succ b ih =>
    rw [Hermite]
    letI : ∀ n, Fintype (Hermite q b n) := ih
    infer_instance

def pivots (q a : ℂ) : ℕ → List ℂ
  | 0 => []
  | b+1 => (q ^ b * a) :: pivots q a b

theorem hermite_card (q b k : ℕ) :
    Fintype.card (Hermite q (b+1) k) =
      ∑ j ∈ Finset.range (k+1), (q ^ j) ^ b * Fintype.card (Hermite q b (k-j)) := by
  rw [← Nat.card_eq_fintype_card,Hermite,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [Finset.sum_range]

/-- Direct determinant integral, in the equivalent lattice-count form.
The successive geometric factors are extracted one column at a time. -/
theorem hermite_series (q : ℕ) (a : ℂ) (b k : ℕ) :
    (Fintype.card (Hermite q b k) : ℂ) * a ^ k = rows (pivots q a b) k := by
  induction b generalizing k with
  | zero =>
    rw [← Nat.card_eq_fintype_card, Hermite, Nat.card_eq_fintype_card,Fintype.card_fin]
    by_cases hk : k = 0 <;> simp [rows,pivots,hk]
  | succ b ih =>
    rw [hermite_card]
    push_cast
    change _ = geometric _ (rows (pivots q a b)) k
    rw [geometric_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [← ih, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j b]
    conv_lhs => rhs; rw [← Nat.add_sub_of_le hj', pow_add]
    ring

end
end GL3LLC.Full.LocalStandard

