import GL3LLC.EpsilonPower

/-!
# Weights and chain multiplicities in special Weil–Deligne blocks

A block of size `m + 1` has a last vector of weight `m / 2`. Removing
that vector gives the unramified correction to the epsilon factor.
The mixed difference of ranks recovers each homogeneous chain count.
-/

namespace GL3LLC.Full

/-- The exponent of the `j`th basis vector in a block of length `m+1`. -/
noncomputable def weight (m j : ℕ) : ℂ := (j : ℂ) - (m : ℂ) / 2

theorem weight_last (m : ℕ) : weight m m = (m : ℂ) / 2 := by
  unfold weight
  ring

theorem weight_succ (m j : ℕ) : weight m (j+1) = weight m j + 1 := by
  unfold weight
  push_cast
  ring

/-- The weights on the quotient by the last basis line. -/
theorem weight_sum_initial (m : ℕ) :
    ∑ j : Fin m, weight m j.val = -(m : ℂ) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs (j : ℕ) : weight (m+1) j = weight m j - 1 / 2 := by
      unfold weight
      push_cast
      ring
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hs, Finset.sum_sub_distrib, ih,
      weight_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

theorem weight_sum (m : ℕ) : ∑ j : Fin (m+1), weight m j.val = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, weight_sum_initial, weight_last]
  ring

private theorem prod_cpow {ι : Type*} (t : Finset ι) (q : ℂ) (hq : q ≠ 0) (f : ι → ℂ) :
    ∏ j ∈ t, q ^ f j = q ^ (∑ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, Complex.cpow_add _ _ hq]

/-- The weight factors make no contribution to a determinant. -/
theorem weight_prod (m : ℕ) (q z : ℂ) (hq : q ≠ 0) :
    (∏ j : Fin (m+1), q ^ (z * weight m j.val)) = 1 := by
  rw [prod_cpow _ _ hq, ← Finset.mul_sum, weight_sum, mul_zero, Complex.cpow_zero]

/-- The correction determinant on the quotient by the monodromy kernel
for an unramified character with Frobenius value `b`. -/
theorem correction_prod (m : ℕ) (q b s : ℂ) (hq : q ≠ 0) :
    (∏ j : Fin m, (-q ^ (-s)) * (b * q ^ (-weight m j.val))) =
      (-b)^m * q ^ ((m : ℂ) * (1/2-s)) := by
  have he (j : Fin m) :
      (-q ^ (-s)) * (b * q ^ (-weight m j.val)) = -b * q ^ (-s + -weight m j.val) := by
    rw [Complex.cpow_add _ _ hq]
    ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_cpow _ _ hq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib, weight_sum_initial]
  congr 2
  ring

section Chains

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Each indexed chain contributes one to the rank from `i` to `j` when
its support contains the two degrees, for `i ≤ j`. -/
def chainRank (c : ι → ℤ × ℤ) (i j : ℤ) : ℕ :=
  Finset.card {t | (c t).1 ≤ i ∧ j ≤ (c t).2}

/-- The number of chains with the specified pair of endpoints. -/
def chainMultiplicity (c : ι → ℤ × ℤ) (i j : ℤ) : ℕ :=
  Finset.card {t | c t = (i,j)}

/-- Mixed differences recover multiplicity, including chains supported
in a single degree. Subtractions take place in the integers. -/
theorem chainMultiplicity_eq (c : ι → ℤ × ℤ) (i j : ℤ) :
    (chainMultiplicity c i j : ℤ) = (chainRank c i j : ℤ) - chainRank c (i-1) j -
      chainRank c i (j+1) + chainRank c (i-1) (j+1) := by
  unfold chainMultiplicity chainRank
  simp only [← Finset.sum_boole, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  cases h : c t with
  | mk a b =>
    simp only [Prod.mk.injEq]
    split_ifs <;> omega

/-- Two families of chains with the same ranks agree up to a permutation
of the indices. Only the ranks in nondecreasing degree order are needed. -/
theorem chains_equiv_of_rank_eq (c : ι → ℤ × ℤ) (d : κ → ℤ × ℤ)
    (hc : ∀ t, (c t).1 ≤ (c t).2) (hd : ∀ t, (d t).1 ≤ (d t).2)
    (hr : ∀ i j, i ≤ j → chainRank c i j = chainRank d i j) :
    ∃ e : ι ≃ κ, ∀ t, d (e t) = c t := by
  have hm (i j : ℤ) : chainMultiplicity c i j = chainMultiplicity d i j := by
    by_cases hij : i ≤ j
    · apply Int.ofNat_inj.mp
      rw [chainMultiplicity_eq, chainMultiplicity_eq, hr i j hij, hr (i-1) j (by omega),
        hr i (j+1) (by omega), hr (i-1) (j+1) (by omega)]
    · have h₁ (t) : c t ≠ (i,j) := fun h => hij (by simpa only [h] using hc t)
      have h₂ (t) : d t ≠ (i,j) := fun h => hij (by simpa only [h] using hd t)
      simp [chainMultiplicity, h₁, h₂]
  let f (p : ℤ × ℤ) : {t // c t = p} ≃ {t // d t = p} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hm p.1 p.2)
  exact ⟨Equiv.ofFiberEquiv f, Equiv.ofFiberEquiv_map f⟩

end Chains

end GL3LLC.Full
