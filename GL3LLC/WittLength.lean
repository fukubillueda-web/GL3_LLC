import GL3LLC.WittReciprocity

/-!
# Extending the length of a polar representative

Inserting d initial zeros realizes the d-fold Verschiebung between
truncated Witt rings. Each old coordinate retains its distance from
the last coordinate. For the character identity we compare Frobenius
of the shifted vector with multiplication by three on a longer lift,
then apply the truncation and coboundary identities.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar

noncomputable section

variable {k : Type} [Field k] {n : ℕ}

/-- Verschiebung by d positions, with the length increased by d. -/
def extend (d : ℕ) (a : Vector k n) : Vector k (n+d) :=
  TruncatedWittVector.mk 3 fun i =>
    if h : d ≤ i.val then a.coeff ⟨i.val-d, by omega⟩ else 0

theorem extend_coeff_of_lt (d : ℕ) (a : Vector k n) (i : Fin (n+d+1)) (hi : i.val < d) :
    (extend d a).coeff i = 0 := dif_neg hi.not_ge

theorem extend_coeff_of_le (d : ℕ) (a : Vector k n) (i : Fin (n+d+1)) (hi : d ≤ i.val) :
    (extend d a).coeff i = a.coeff ⟨i.val-d, by omega⟩ := dif_pos hi

theorem extend_coeff_shift (d : ℕ) (a : Vector k n) (i : Fin (n+1)) :
    (extend d a).coeff ⟨i.val+d, by omega⟩ = a.coeff i := by
  rw [extend_coeff_of_le d a _ (by dsimp; omega)]
  simp

theorem extend_injective (d : ℕ) : Function.Injective (extend (k := k) (n := n) d) := by
  intro a b h
  ext1 i
  rw [← extend_coeff_shift d a i, h, extend_coeff_shift]

@[simp] theorem extend_zero (a : Vector k n) : extend 0 a = a := by
  ext1 i
  exact extend_coeff_of_le _ _ _ (Nat.zero_le _)

@[simp] theorem extend_succ_coeff_zero (d : ℕ) (a : Vector k n) :
    (extend (d+1) a).coeff 0 = 0 := extend_coeff_of_lt _ _ _ (Nat.succ_pos _)

@[simp] theorem extend_succ_coeff_succ (d : ℕ) (a : Vector k n) (i : Fin (n+d+1)) :
    (extend (d+1) a).coeff i.succ = (extend d a).coeff i := by
  by_cases hi : d ≤ i.val
  · rw [extend_coeff_of_le (d+1) a i.succ (Nat.succ_le_succ hi), extend_coeff_of_le _ _ _ hi]
    simp only [Fin.val_succ, Nat.add_sub_add_right]
  rw [extend_coeff_of_lt (d+1) a i.succ (Nat.succ_lt_succ (lt_of_not_ge hi)),
    extend_coeff_of_lt _ _ _ (lt_of_not_ge hi)]

theorem extend_truncate (d n : ℕ) (x : WittVector 3 k⸨X⸩) :
    extend d (WittVector.truncate (n+1) x) =
      WittVector.truncate (n+d+1) (WittVector.verschiebung^[d] x) := by
  ext1 i
  rw [WittVector.coeff_truncate]
  rcases lt_or_ge i.val d with hi | hi
  · rw [extend_coeff_of_lt _ _ _ hi, WittVector.iterate_verschiebung_coeff_eq_zero _ hi]
  rw [extend_coeff_of_le _ _ _ hi, WittVector.coeff_truncate]
  simpa only [Nat.sub_add_cancel hi] using
    (WittVector.iterate_verschiebung_coeff x d (i.val-d)).symm

@[simp] theorem standard_extend_iff (d : ℕ) (a : Vector k n) :
    Standard (extend d a) ↔ Standard a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← ih]
    constructor
    · intro h i
      simpa only [extend_succ_coeff_succ] using h i.succ
    intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Polar]
    · rw [extend_succ_coeff_succ]
      exact h j

@[simp] theorem fil_extend_iff (d : ℕ) (a : Vector k n) (N : ℕ) :
    Fil N (extend d a) ↔ Fil N a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← ih]
    constructor
    · intro h i
      simpa only [extend_succ_coeff_succ,Fin.val_succ, ← Nat.add_assoc, Nat.add_sub_add_right] using h i.succ
    intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa only [extend_succ_coeff_succ,Fin.val_succ, ← Nat.add_assoc, Nat.add_sub_add_right] using h j

@[simp] theorem weight_extend (d : ℕ) (a : Vector k n) : weight (extend d a) = weight a := by
  apply le_antisymm
  · rw [← fil_iff_weight_le, fil_extend_iff, fil_iff_weight_le]
  rw [← fil_iff_weight_le, ← fil_extend_iff d, fil_iff_weight_le]

@[simp] theorem D_extend (d : ℕ) (a : Vector k n) : D (extend d a) = D a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← ih, D_eq_sum, Fin.sum_univ_succ, term_of_zero _ _ (extend_succ_coeff_zero d a),
      zero_add, D_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [term, extend_succ_coeff_succ, Fin.val_succ, ← Nat.add_assoc, Nat.add_sub_add_right]

theorem extend_succ (d : ℕ) (a : Vector k n) :
    extend (d+1) a = extend 1 (extend d a) := by
  ext1 i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [extend_succ_coeff_zero, extend_succ_coeff_zero 0]
  rw [extend_succ_coeff_succ, extend_succ_coeff_succ 0, extend_zero]

theorem extend_add (d : ℕ) (a b : Vector k n) :
    extend d (a+b) = extend d a + extend d b := by
  obtain ⟨x,rfl⟩ := WittVector.truncate_surjective 3 (n+1) k⸨X⸩ a
  obtain ⟨y,rfl⟩ := WittVector.truncate_surjective 3 (n+1) k⸨X⸩ b
  have hi : WittVector.verschiebung^[d] (x+y) =
      WittVector.verschiebung^[d] x + WittVector.verschiebung^[d] y := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply',ih,map_add,
        Function.iterate_succ_apply',Function.iterate_succ_apply']
  rw [← map_add,extend_truncate,hi,map_add,extend_truncate,extend_truncate]

@[simp] theorem extend_last (d n : ℕ) (x : k⸨X⸩) :
    extend d (last n x) = last (n+d) x := by
  let y := WittVector.mk 3 (fun _ => x)
  change extend d (last n (y.coeff 0)) = last (n+d) (y.coeff 0)
  rw [← truncate_verschiebung, ← truncate_verschiebung, extend_truncate,
    ← Function.iterate_add_apply, Nat.add_comm d n]

variable [Finite k] [CharP k 3]

omit [Finite k] in
private theorem frobenius_extend (x : WittVector 3 k⸨X⸩) (n : ℕ) :
    mapW (n+2) (frobenius k⸨X⸩ 3) (extend 1 (WittVector.truncate (n+1) x)) =
      WittVector.truncate (n+2) x * 3 := by
  rw [← show (WittVector.truncate (n+2) (3 : WittVector 3 k⸨X⸩)) = 3 from map_ofNat _ _,
    ← map_mul]
  ext1 i
  rw [mapW_coeff, WittVector.coeff_truncate, frobenius_def]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [extend_succ_coeff_zero 0, zero_pow (by decide)]
    exact (WittVector.mul_charP_coeff_zero x).symm
  rw [extend_succ_coeff_succ 0, extend_zero, WittVector.coeff_truncate]
  exact (WittVector.mul_charP_coeff_succ x j.val).symm

private theorem character_extend_one (a : Vector k n) :
    character (extend 1 a) = character a := by
  obtain ⟨x,rfl⟩ := WittVector.truncate_surjective 3 (n+1) k⸨X⸩ a
  let b := WittVector.truncate (n+2) x
  have ht := character_truncate b (Nat.le_succ n)
  have he : TruncatedWittVector.truncate (Nat.succ_le_succ (Nat.le_succ n)) b =
      WittVector.truncate (n+1) x := by
    ext1 i
    simp [b]
  rw [he, Nat.add_sub_cancel_left, pow_one] at ht
  have hc := character_coboundary (extend 1 (WittVector.truncate (n+1) x))
  rw [character_sub, mul_inv_eq_one,frobenius_extend] at hc
  rw [← hc,ht]
  change character (b * 3) = character b ^ 3
  rw [show b * 3 = b + b + b by ring, character_add, character_add, pow_succ, sq]

/-- Increasing the length by Verschiebung preserves the character on
the entire multiplicative group. -/
@[simp] theorem character_extend (d : ℕ) (a : Vector k n) :
    character (extend d a) = character a := by
  induction d with
  | zero => rw [extend_zero]
  | succ d ih => rw [extend_succ,character_extend_one,ih]

end
end GL3LLC.WittPolar
