import GL3LLC.WittPolar

/-!
# Counting standard polar Witt vectors

At filtration bound N and length N+1, write a positive weight d ≤ N
as a power of three times j prime to three. This specifies the unique
coordinate and Laurent exponent contributing the coefficient of weight d.
The resulting enumeration also covers N = 0.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.WittPolar

noncomputable section

variable (N : ℕ)

/-- A Laurent coefficient in coordinate i, subject to the polar and
weighted filtration bounds. -/
def Allowed (i : Fin (N+1)) (j : ℤ) : Prop :=
  j < 0 ∧ (¬ (3 : ℤ) ∣ j) ∧ -(N : ℤ) ≤ 3 ^ (N - i.val) * j

abbrev Position := {p : Fin (N+1) × ℤ // Allowed N p.1 p.2}

private theorem exponent_bound {r s : ℕ} {j l : ℤ} (hj : ¬ 3 ∣ j)
    (he : 3 ^ r * j = 3 ^ s * l) : s ≤ r := by
  by_contra hn
  apply hj
  apply Int.dvd_of_mul_dvd_mul_left (show (3 : ℤ) ^ r ≠ 0 by positivity)
  rw [he, ← pow_succ]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) l

private def positionIndex (p : Position N) : Fin N :=
  ⟨(-(3 ^ (N - p.val.1.val) * p.val.2)).toNat - 1, by
    have h := p.property.2.2
    have hneg := mul_neg_of_pos_of_neg (show (0 : ℤ) < 3 ^ (N - p.val.1.val) by positivity)
      p.property.1
    omega⟩

private theorem positionIndex_injective : Function.Injective (positionIndex N) := by
  rintro ⟨⟨i,j⟩,hj⟩ ⟨⟨k,l⟩,hl⟩ h
  change Allowed N i j at hj
  change Allowed N k l at hl
  have he : 3 ^ (N - i.val) * j = 3 ^ (N - k.val) * l := by
    have h₁ := mul_neg_of_pos_of_neg (show (0 : ℤ) < 3 ^ (N - i.val) by positivity) hj.1
    have h₂ := mul_neg_of_pos_of_neg (show (0 : ℤ) < 3 ^ (N - k.val) by positivity) hl.1
    have hv := congrArg Fin.val h
    simp only [positionIndex] at hv
    omega
  have h₁ := exponent_bound hj.2.1 he
  have h₂ := exponent_bound hl.2.1 he.symm
  have hik : i = k := Fin.ext (by omega)
  subst k
  have hjl : j = l := mul_left_cancel₀ (by positivity) he
  subst l
  rfl

private theorem positionIndex_surjective : Function.Surjective (positionIndex N) := by
  intro d
  obtain ⟨e,j,hj,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.succ_ne_zero d.val) 3 (by decide)
  have hjpos : 0 < j := Nat.pos_of_ne_zero (fun h => hj (h ▸ dvd_zero _))
  have heN : e ≤ N := by
    have := Nat.lt_pow_self (n := e) (show 1 < 3 by decide)
    have := Nat.le_mul_of_pos_right (3 ^ e) hjpos
    omega
  let i : Fin (N+1) := ⟨N - e, by omega⟩
  have heq : 3 ^ (N - i.val) * (-(j:ℤ)) = -((d.val : ℤ) + 1) := by
    rw [show N - i.val = e by dsimp [i]; omega, mul_neg]
    exact congrArg Neg.neg (by exact_mod_cast he.symm)
  have ha : Allowed N i (-(j:ℤ)) := by
    refine ⟨by omega, ?_, by rw [heq]; omega⟩
    rw [dvd_neg]
    exact_mod_cast hj
  refine ⟨⟨(i,-(j:ℤ)),ha⟩, Fin.ext ?_⟩
  simp only [positionIndex,heq]
  omega

/-- Weight minus one indexes all allowed coefficients exactly once. -/
def positionEquiv : Position N ≃ Fin N :=
  Equiv.ofBijective (positionIndex N)
    ⟨positionIndex_injective N, positionIndex_surjective N⟩

variable (k : Type*) [Field k]

/-- The standard filtration predicate is precisely support on the
allowed Laurent coefficient positions. -/
theorem standard_fil_iff (a : Vector k N) :
    Standard a ∧ Fil N a ↔
      ∀ i j, (a.coeff i).coeff j ≠ 0 → Allowed N i j := by
  constructor
  · rintro ⟨hs,hf⟩ i j h
    exact ⟨(hs i j h).1, (hs i j h).2, (hf i).trans
      (mul_le_mul_of_nonneg_left (order_le_of_coeff_ne_zero h) (by positivity))⟩
  · intro h
    refine ⟨fun i j hj => ⟨(h i j hj).1, (h i j hj).2.1⟩, fun i => ?_⟩
    by_cases hi : a.coeff i = 0
    · simp [hi]
    exact (h i _ (mt coeff_order_eq_zero.mp hi)).2.2

private def coordinate (c : Position N → k) (i : Fin (N+1)) : k⸨X⸩ := by
  classical
  refine HahnSeries.mk (fun j => if h : Allowed N i j then c ⟨(i,j),h⟩ else 0) ?_
  apply Set.Finite.isPWO
  refine (Set.finite_Ico (-(N : ℤ)) 0).subset ?_
  intro j hj
  by_cases h : Allowed N i j
  · have hmul := mul_le_mul_of_nonpos_right
      (show (1 : ℤ) ≤ 3 ^ (N - i.val) by exact one_le_pow₀ (by decide)) h.1.le
    rw [one_mul] at hmul
    exact ⟨h.2.2.trans hmul,h.1⟩
  · exact (hj (dif_neg h)).elim

private def ofCoefficients (c : Position N → k) : {a : Vector k N // Standard a ∧ Fil N a} := by
  classical
  refine ⟨TruncatedWittVector.mk 3 (coordinate N k c), (standard_fil_iff N k _).mpr ?_⟩
  intro i j h
  rw [TruncatedWittVector.coeff_mk] at h
  by_contra hn
  exact h (dif_neg hn)

/-- A standard vector of weight at most N consists of independent
coefficients at the allowed positions. This is a set equivalence. -/
def coefficientEquiv : {a : Vector k N // Standard a ∧ Fil N a} ≃ (Position N → k) where
  toFun a p := (a.val.coeff p.val.1).coeff p.val.2
  invFun := ofCoefficients N k
  left_inv a := by
    classical
    apply Subtype.ext
    apply TruncatedWittVector.ext
    intro i
    apply HahnSeries.ext
    funext j
    simp only [ofCoefficients, TruncatedWittVector.coeff_mk, coordinate]
    split_ifs with h
    · rfl
    · exact (not_ne_iff.mp (mt ((standard_fil_iff N k _).mp a.property i j) h)).symm
  right_inv c := by
    classical
    funext p
    simp only [ofCoefficients, TruncatedWittVector.coeff_mk, coordinate, dif_pos p.property]

/-- One coefficient for each possible positive weight up to N. -/
def standardEquiv (k : Type*) [Field k] (N : ℕ) : {a : Vector k N // Standard a ∧ Fil N a} ≃ (Fin N → k) :=
  (coefficientEquiv N k).trans (Equiv.arrowCongr (positionEquiv N) (Equiv.refl k))

instance standard_finite (k : Type*) [Field k] [Finite k] (N : ℕ) : Finite {a : Vector k N // Standard a ∧ Fil N a} :=
  Finite.of_equiv _ (standardEquiv k N).symm

theorem standard_card (k : Type*) [Field k] [Finite k] (N : ℕ) :
    Nat.card {a : Vector k N // Standard a ∧ Fil N a} = Nat.card k ^ N := by
  rw [Nat.card_congr (standardEquiv k N), Nat.card_fun, Nat.card_fin]

end
end GL3LLC.WittPolar
