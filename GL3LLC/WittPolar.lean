import GL3LLC.WittDifferential
import GL3LLC.LaurentSupport

/-!
# Pole orders of polar Witt representatives

The highest weight of a nonzero standard vector occurs at one index.
Indeed, the power of three dividing the weight records the distance of
that index from the last coordinate. This argument also applies after
restricting the sum to any subset of coordinates.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.WittPolar

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

/-- We index the length by its predecessor, so that length one corresponds to n=0. -/
abbrev Vector (k : Type*) [Field k] (n : ℕ) := TruncatedWittVector 3 (n+1) k⸨X⸩

def Polar (f : k⸨X⸩) : Prop :=
  ∀ j : ℤ, f.coeff j ≠ 0 → j < 0 ∧ ¬ (3 : ℤ) ∣ j

def Standard (a : Vector k n) : Prop := ∀ i, Polar (a.coeff i)

/-- The Laurent order is defined to be zero on zero, which causes no
exception in the filtration at nonnegative indices. -/
def Fil (N : ℕ) (a : Vector k n) : Prop :=
  ∀ i : Fin (n+1), -(N : ℤ) ≤ (3 : ℤ) ^ (n - i.val) * (a.coeff i).order

def termWeight (a : Vector k n) (i : Fin (n+1)) : ℕ :=
  3 ^ (n - i.val) * (-(a.coeff i).order).toNat

def weight (a : Vector k n) : ℕ := Finset.univ.sup (termWeight a)

/-- Differentiation with respect to the Laurent variable. -/
def derivation (k : Type*) [Field k] : Derivation k k⸨X⸩ k⸨X⸩ where
  toFun := LaurentSeries.derivative (V := k) k
  map_add' x y := map_add (LaurentSeries.derivative k) x y
  map_smul' c x := by
    change LaurentSeries.derivative k (algebraMap k k⸨X⸩ c * x) =
      c • LaurentSeries.derivative k x
    rw [LaurentSeries.algebraMap_apply, C_apply, single_zero_mul_eq_smul]
    exact map_smul (LaurentSeries.derivative k) c x
  map_one_eq_zero' := by
    change LaurentSeries.derivative k (1 : k⸨X⸩) = 0
    simpa only [Nat.cast_one] using LaurentSupport.derivative_natCast_zero (k := k) 1
  leibniz' x y := LaurentSupport.derivative_mul x y

def D (a : Vector k n) : k⸨X⸩ := WittDifferential.truncatedD (derivation k) n a

def term (a : Vector k n) (i : Fin (n+1)) : k⸨X⸩ :=
  (a.coeff i) ^ (3 ^ (n - i.val) - 1) * LaurentSeries.derivative k (a.coeff i)

theorem D_eq_sum (a : Vector k n) : D a = ∑ i, term a i :=
  WittDifferential.truncatedD_apply (derivation k) n a

theorem D_add (a b : Vector k n) : D (a+b) = D a + D b :=
  WittDifferential.truncatedD_add (derivation k) n a b

@[simp] theorem D_zero : D (0 : Vector k n) = 0 :=
  map_zero (WittDifferential.truncatedD (derivation k) n)

theorem termWeight_eq (a : Vector k n) (i : Fin (n+1)) :
    termWeight a i = (-((3 : ℤ) ^ (n - i.val) * (a.coeff i).order)).toNat := by
  rw [termWeight, ← mul_neg]
  by_cases h : (a.coeff i).order ≤ 0
  · rw [Int.toNat_mul (by positivity) (by omega)]
    have he : (3:ℤ) ^ (n - i.val) = ((3 ^ (n - i.val) : ℕ) : ℤ) := by simp
    rw [he,Int.toNat_natCast]
  rw [Int.toNat_of_nonpos (show -(a.coeff i).order ≤ 0 by omega), mul_zero,
    Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega))]

theorem termWeight_le (a : Vector k n) (i : Fin (n+1)) : termWeight a i ≤ weight a :=
  Finset.le_sup (Finset.mem_univ i)

theorem fil_iff_weight_le (N : ℕ) (a : Vector k n) : Fil N a ↔ weight a ≤ N := by
  simp only [Fil, weight, Finset.sup_le_iff, Finset.mem_univ, forall_const,
    termWeight_eq, Int.toNat_le, neg_le]

theorem Polar.order_neg {f : k⸨X⸩} (hp : Polar f) (hf : f ≠ 0) : f.order < 0 :=
  (hp _ (mt coeff_order_eq_zero.mp hf)).1

theorem Polar.not_dvd_order {f : k⸨X⸩} (hp : Polar f) (hf : f ≠ 0) : ¬ (3 : ℤ) ∣ f.order :=
  (hp _ (mt coeff_order_eq_zero.mp hf)).2

theorem Polar.not_dvd_pole {f : k⸨X⸩} (hp : Polar f) (hf : f ≠ 0) :
    ¬ (3 : ℕ) ∣ (-f.order).toNat := by
  intro h
  have hh : (3 : ℤ) ∣ ((-f.order).toNat : ℤ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hp.order_neg hf).le), dvd_neg] at hh
  exact hp.not_dvd_order hf hh

theorem termWeight_of_zero (a : Vector k n) (i : Fin (n+1)) (h : a.coeff i = 0) :
    termWeight a i = 0 := by simp [termWeight,h]

theorem term_of_zero (a : Vector k n) (i : Fin (n+1)) (h : a.coeff i = 0) :
    term a i = 0 := by simp [term,h]

theorem termWeight_pos (a : Vector k n) (ha : Standard a) (i : Fin (n+1)) (hi : a.coeff i ≠ 0) :
    0 < termWeight a i := by
  have h := (ha i).order_neg hi
  exact Nat.mul_pos (by positivity) (by omega)

theorem termWeight_cast (a : Vector k n) (ha : Standard a) (i : Fin (n+1)) :
    (termWeight a i : ℤ) = -((3 : ℤ) ^ (n - i.val) * (a.coeff i).order) := by
  have ho : (a.coeff i).order ≤ 0 := by
    by_cases h : a.coeff i = 0
    · simp [h]
    exact ((ha i).order_neg h).le
  rw [termWeight_eq, Int.toNat_of_nonneg
    (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) ho))]

private theorem exponent_le {r s u v : ℕ} (hu : ¬ 3 ∣ u)
    (he : 3 ^ r * u = 3 ^ s * v) : s ≤ r := by
  by_contra hn
  apply hu
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 ^ r by positivity)
  rw [he, ← pow_succ]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) v

/-- On nonzero standard coordinates, the weight determines the index. -/
theorem termWeight_injective (a : Vector k n) (ha : Standard a) {i j : Fin (n+1)}
    (h : termWeight a i = termWeight a j) (hi : 0 < termWeight a i) : i = j := by
  have hni : a.coeff i ≠ 0 := fun e => hi.ne' (termWeight_of_zero a i e)
  have hnj : a.coeff j ≠ 0 := fun e => hi.ne' (h.trans (termWeight_of_zero a j e))
  have h₁ := exponent_le ((ha i).not_dvd_pole hni) h
  have h₂ := exponent_le ((ha j).not_dvd_pole hnj) h.symm
  exact Fin.ext (by omega)

theorem exists_nonzero (a : Vector k n) (hne : a ≠ 0) : ∃ i, a.coeff i ≠ 0 := by
  by_contra! h
  exact hne (TruncatedWittVector.ext fun i => (h i).trans
    (TruncatedWittVector.coeff_zero _ _ _ i).symm)

theorem weight_pos (a : Vector k n) (ha : Standard a) (hne : a ≠ 0) : 0 < weight a := by
  obtain ⟨i,hi⟩ := exists_nonzero a hne
  exact (termWeight_pos a ha i hi).trans_le (termWeight_le a i)

theorem unique_highest (a : Vector k n) (ha : Standard a) (hne : a ≠ 0) :
    ∃! i, termWeight a i = weight a := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (termWeight a)
  refine ⟨i,hi.symm,?_⟩
  intro j hj
  exact termWeight_injective a ha (hj.trans hi) (hj.symm ▸ weight_pos a ha hne)

theorem derivative_order_ge (f : k⸨X⸩) (hf : LaurentSeries.derivative k f ≠ 0) :
    f.order - 1 ≤ (LaurentSeries.derivative k f).order := by
  by_contra! h
  apply hf
  rw [← coeff_order_eq_zero, LaurentSupport.derivative_coeff,
    coeff_eq_zero_of_lt_order (x := f) (by omega), mul_zero]

private theorem order_arithmetic (j : ℤ) (r : ℕ) :
    ((3 ^ r - 1 : ℕ) • j) + (j - 1) = (3 : ℤ) ^ r * j - 1 := by
  rw [nsmul_eq_mul, Int.ofNat_sub (Nat.one_le_pow r 3 (by decide)),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem term_order_ge (a : Vector k n) (i : Fin (n+1)) (h : term a i ≠ 0) :
    (3 : ℤ) ^ (n - i.val) * (a.coeff i).order - 1 ≤ (term a i).order := by
  unfold term at h ⊢
  rw [order_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), order_pow,
    ← order_arithmetic]
  exact add_le_add_right (derivative_order_ge _ (right_ne_zero_of_mul h)) _

/-- No coefficient of the differential can occur below the order
allowed by the filtration. This bound needs no polar hypothesis. -/
theorem term_coeff_zero (a : Vector k n) (i : Fin (n+1)) (j : ℤ)
    (hj : j < -(termWeight a i : ℤ) - 1) : (term a i).coeff j = 0 := by
  by_cases h : term a i = 0
  · rw [h, coeff_zero]
  apply coeff_eq_zero_of_lt_order
  apply lt_of_lt_of_le _ (term_order_ge a i h)
  rw [termWeight_eq] at hj
  omega

theorem sum_coeff_zero (a : Vector k n) (s : Finset (Fin (n+1))) (j : ℤ)
    (hj : j < -↑(s.sup (termWeight a)) - 1) :
    (∑ i ∈ s, term a i).coeff j = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => term_coeff_zero _ _ _ ?_
  have h : termWeight a i ≤ s.sup (termWeight a) := Finset.le_sup hi
  omega

theorem D_coeff_zero (N : ℕ) (a : Vector k n) (ha : Fil N a) (j : ℤ)
    (hj : j < -(N : ℤ) - 1) : (D a).coeff j = 0 := by
  rw [D_eq_sum]
  apply sum_coeff_zero
  have h := (fil_iff_weight_le N a).mp ha
  unfold weight at h
  omega

variable [CharP k 3]

theorem Polar.derivative_leading {f : k⸨X⸩} (hp : Polar f) (hf : f ≠ 0) :
    (LaurentSeries.derivative k f).coeff (f.order - 1) ≠ 0 := by
  rw [LaurentSupport.derivative_coeff, sub_add_cancel, Int.cast_sub, Int.cast_one, sub_add_cancel]
  exact mul_ne_zero (fun h => hp.not_dvd_order hf ((CharP.intCast_eq_zero_iff k 3 _).mp h))
    (mt coeff_order_eq_zero.mp hf)

theorem Polar.derivative_ne_zero {f : k⸨X⸩} (hp : Polar f) (hf : f ≠ 0) :
    LaurentSeries.derivative k f ≠ 0 := by
  intro h
  exact hp.derivative_leading hf (by rw [h,coeff_zero])

theorem Polar.derivative_order {f : k⸨X⸩} (hp : Polar f) (hf : f ≠ 0) :
    (LaurentSeries.derivative k f).order = f.order - 1 :=
  le_antisymm (order_le_of_coeff_ne_zero (hp.derivative_leading hf))
    (derivative_order_ge f (hp.derivative_ne_zero hf))

theorem term_ne_zero (a : Vector k n) (ha : Standard a) (i : Fin (n+1)) (hi : a.coeff i ≠ 0) :
    term a i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hi) ((ha i).derivative_ne_zero hi)

theorem order_term (a : Vector k n) (ha : Standard a) (i : Fin (n+1)) (hi : a.coeff i ≠ 0) :
    (term a i).order = -(termWeight a i : ℤ) - 1 := by
  rw [term, order_mul (pow_ne_zero _ hi) ((ha i).derivative_ne_zero hi), order_pow,
    (ha i).derivative_order hi, order_arithmetic, termWeight_cast a ha i, neg_neg]

omit [CharP k 3] in
private theorem leading_pow (f : k⸨X⸩) (r : ℕ) :
    (f ^ r).leadingCoeff = f.leadingCoeff ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero, leadingCoeff_one]
  | succ r ih => rw [pow_succ, leadingCoeff_mul, ih, pow_succ]

theorem term_leading (a : Vector k n) (ha : Standard a) (i : Fin (n+1)) (hi : a.coeff i ≠ 0) :
    (term a i).leadingCoeff =
      ((a.coeff i).order : k) * (a.coeff i).leadingCoeff ^ (3 ^ (n - i.val) : ℕ) := by
  rw [term, leadingCoeff_mul, leading_pow, leadingCoeff_eq (x := LaurentSeries.derivative k _),
    (ha i).derivative_order hi, LaurentSupport.derivative_coeff, Int.cast_sub, Int.cast_one,
    sub_add_cancel, sub_add_cancel, ← leadingCoeff_eq]
  rw [mul_left_comm, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ 3 (by decide))]

/-- At the largest weight in a set of coordinates only one summand
contributes to the Laurent coefficient. -/
theorem sum_leading_eq (a : Vector k n) (ha : Standard a) (s : Finset (Fin (n+1)))
    (i : Fin (n+1)) (hi : i ∈ s) (hpos : 0 < termWeight a i)
    (htop : s.sup (termWeight a) = termWeight a i) :
    (∑ j ∈ s, term a j).coeff (-(termWeight a i : ℤ) - 1) = (term a i).leadingCoeff := by
  rw [coeff_sum, Finset.sum_eq_single_of_mem i hi]
  · have hne : a.coeff i ≠ 0 := fun h => hpos.ne' (termWeight_of_zero a i h)
    rw [leadingCoeff_eq, order_term a ha i hne]
  intro j hj hji
  have hle : termWeight a j ≤ s.sup (termWeight a) := Finset.le_sup hj
  have hlt : termWeight a j < termWeight a i :=
    lt_of_le_of_ne (htop ▸ hle) fun h => hji (termWeight_injective a ha h.symm hpos).symm
  exact term_coeff_zero _ _ _ (by omega)

theorem sum_leading_ne_zero (a : Vector k n) (ha : Standard a) (s : Finset (Fin (n+1)))
    (hp : 0 < s.sup (termWeight a)) :
    (∑ i ∈ s, term a i).coeff (-↑(s.sup (termWeight a)) - 1) ≠ 0 := by
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at hp
  obtain ⟨i,hi,hw⟩ := s.exists_mem_eq_sup hs (termWeight a)
  rw [hw] at hp ⊢
  rw [sum_leading_eq a ha s i hi hp hw, Ne, leadingCoeff_eq_zero]
  exact term_ne_zero a ha i fun h => hp.ne' (termWeight_of_zero a i h)

theorem sum_ne_zero (a : Vector k n) (ha : Standard a) (s : Finset (Fin (n+1)))
    (hp : 0 < s.sup (termWeight a)) :
    (∑ i ∈ s, term a i) ≠ 0 := by
  intro h
  exact sum_leading_ne_zero a ha s hp (by rw [h, coeff_zero])

theorem order_sum (a : Vector k n) (ha : Standard a) (s : Finset (Fin (n+1)))
    (hp : 0 < s.sup (termWeight a)) :
    (∑ i ∈ s, term a i).order = -↑(s.sup (termWeight a)) - 1 := by
  refine le_antisymm (order_le_of_coeff_ne_zero (sum_leading_ne_zero a ha s hp)) ?_
  by_contra! h
  exact sum_ne_zero a ha s hp (coeff_order_eq_zero.mp (sum_coeff_zero a s _ h))

theorem D_ne_zero (a : Vector k n) (ha : Standard a) (hne : a ≠ 0) : D a ≠ 0 := by
  rw [D_eq_sum]
  exact sum_ne_zero a ha _ (weight_pos a ha hne)

/-- The differential of a nonzero standard polar representative has
pole order exactly one more than its maximum weight. -/
theorem order_D (a : Vector k n) (ha : Standard a) (hne : a ≠ 0) :
    (D a).order = -(weight a : ℤ) - 1 := by
  rw [D_eq_sum]
  exact order_sum a ha _ (weight_pos a ha hne)

theorem D_leading (a : Vector k n) (ha : Standard a) (hne : a ≠ 0)
    (i : Fin (n+1)) (hi : termWeight a i = weight a) :
    (D a).coeff (-(weight a : ℤ) - 1) =
      ((a.coeff i).order : k) * (a.coeff i).leadingCoeff ^ (3 ^ (n - i.val) : ℕ) := by
  have hp := weight_pos a ha hne
  rw [← hi] at hp ⊢
  rw [D_eq_sum, sum_leading_eq a ha _ i (Finset.mem_univ _) hp hi.symm]
  exact term_leading a ha i (fun h => hp.ne' (termWeight_of_zero a i h))

end
end GL3LLC.WittPolar
