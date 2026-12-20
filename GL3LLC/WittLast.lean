import GL3LLC.WittPolar
import Mathlib.RingTheory.WittVector.Identities

/-!
# Changing the last Witt coefficient

The last-coordinate inclusion at length n+1 is the n-fold Verschiebung
followed by truncation. Its image is additive, and adding it to any
Witt vector changes just the last coordinate.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.WittPolar

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

def last (n : ℕ) (x : k⸨X⸩) : Vector k n :=
  TruncatedWittVector.mk 3 fun i => if i = Fin.last n then x else 0

theorem last_coeff (n : ℕ) (x : k⸨X⸩) (i : Fin (n+1)) :
    (last n x).coeff i = if i = Fin.last n then x else 0 := rfl

@[simp] theorem last_coeff_last (n : ℕ) (x : k⸨X⸩) :
    (last n x).coeff (Fin.last n) = x := if_pos rfl

theorem last_coeff_of_ne (n : ℕ) (x : k⸨X⸩) (i : Fin (n+1)) (hi : i ≠ Fin.last n) :
    (last n x).coeff i = 0 := if_neg hi

theorem truncate_verschiebung (n : ℕ) (x : WittVector 3 k⸨X⸩) :
    WittVector.truncate (n+1) (WittVector.verschiebung^[n] x) = last n (x.coeff 0) := by
  ext1 i
  rw [WittVector.coeff_truncate, last_coeff]
  split_ifs with hi
  · rw [hi, Fin.val_last]
    simpa only [zero_add] using WittVector.iterate_verschiebung_coeff x n 0
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ (by_contra fun h => hi (Fin.eq_last_of_not_lt h))

@[simp] theorem last_zero (n : ℕ) : last n (0 : k⸨X⸩) = 0 := by
  ext1 i
  simp [last_coeff]

theorem last_add (n : ℕ) (x y : k⸨X⸩) : last n (x+y) = last n x + last n y := by
  let X := WittVector.mk 3 (fun _ => x)
  let Y := WittVector.mk 3 (fun _ => y)
  have he (r : ℕ) : WittVector.verschiebung^[r] (X+Y) =
      WittVector.verschiebung^[r] X + WittVector.verschiebung^[r] Y := by
    induction r with
    | zero => rfl
    | succ r ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have h := congrArg (WittVector.truncate (n+1)) (he n)
  rw [map_add, truncate_verschiebung, truncate_verschiebung, truncate_verschiebung,
    WittVector.add_coeff_zero] at h
  exact h

@[simp] theorem last_neg (n : ℕ) (x : k⸨X⸩) : last n (-x) = -last n x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← last_add, neg_add_cancel, last_zero]

theorem last_sub (n : ℕ) (x y : k⸨X⸩) : last n (x-y) = last n x - last n y := by
  rw [sub_eq_add_neg, last_add, last_neg, sub_eq_add_neg]

theorem fil_last_iff (n N : ℕ) (x : k⸨X⸩) :
    Fil N (last n x) ↔ -(N : ℤ) ≤ x.order := by
  constructor
  · intro h
    simpa only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, last_coeff_last] using h (Fin.last n)
  intro h i
  by_cases hi : i = Fin.last n
  · simpa only [hi, Fin.val_last, Nat.sub_self, pow_zero, one_mul, last_coeff_last] using h
  · simp [last_coeff_of_ne n x i hi]

/-- A disjoint sum in the truncated ring has coordinatewise addition. -/
theorem coeff_add_of_disjoint (a b : Vector k n)
    (hab : ∀ i, a.coeff i = 0 ∨ b.coeff i = 0) (i : Fin (n+1)) :
    (a+b).coeff i = a.coeff i + b.coeff i := by
  have h (j : ℕ) : a.out.coeff j = 0 ∨ b.out.coeff j = 0 := by
    by_cases hj : j < n+1
    · have he := hab ⟨j,hj⟩
      rwa [← TruncatedWittVector.coeff_out, ← TruncatedWittVector.coeff_out b] at he
    · left
      exact dif_neg hj
  change (a.out+b.out).coeff i.val = _
  rw [WittVector.coeff_add_of_disjoint _ _ _ h, TruncatedWittVector.coeff_out,
    TruncatedWittVector.coeff_out]

private theorem add_last_disjoint (a : Vector k n) (h : a.coeff (Fin.last n) = 0)
    (x : k⸨X⸩) (i : Fin (n+1)) :
    (a + last n x).coeff i = a.coeff i + (last n x).coeff i := by
  apply coeff_add_of_disjoint
  intro j
  by_cases hj : j = Fin.last n
  · exact Or.inl (hj.symm ▸ h)
  · exact Or.inr (last_coeff_of_ne n x j hj)

theorem add_last_coeff (a : Vector k n) (x : k⸨X⸩) (i : Fin (n+1)) :
    (a + last n x).coeff i = a.coeff i + (last n x).coeff i := by
  let b : Vector k n := TruncatedWittVector.mk 3 fun j =>
    if j = Fin.last n then 0 else a.coeff j
  have hb : b.coeff (Fin.last n) = 0 := if_pos rfl
  have h : b + last n (a.coeff (Fin.last n)) = a := by
    ext1 j
    rw [add_last_disjoint b hb, last_coeff]
    simp only [b, TruncatedWittVector.coeff_mk]
    split_ifs with e
    · rw [e,zero_add]
    · rw [add_zero]
  conv_lhs => rw [← h, add_assoc, ← last_add, add_last_disjoint b hb]
  rw [last_coeff, last_coeff]
  simp only [b, TruncatedWittVector.coeff_mk]
  split_ifs with e
  · rw [e,zero_add]
  · rw [add_zero]

@[simp] theorem add_last_coeff_last (a : Vector k n) (x : k⸨X⸩) :
    (a + last n x).coeff (Fin.last n) = a.coeff (Fin.last n) + x := by
  rw [add_last_coeff, last_coeff_last]

theorem add_last_coeff_of_ne (a : Vector k n) (x : k⸨X⸩) (i : Fin (n+1)) (hi : i ≠ Fin.last n) :
    (a + last n x).coeff i = a.coeff i := by
  rw [add_last_coeff, last_coeff_of_ne n x i hi, add_zero]

theorem term_last (a : Vector k n) :
    term a (Fin.last n) = LaurentSeries.derivative k (a.coeff (Fin.last n)) := by
  rw [term, Fin.val_last, Nat.sub_self, pow_zero, Nat.sub_self, pow_zero, one_mul]

@[simp] theorem D_last (n : ℕ) (x : k⸨X⸩) :
    D (last n x) = LaurentSeries.derivative k x := by
  rw [D_eq_sum, Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · rw [term_last, last_coeff_last]
  · intro i _ hi
    exact term_of_zero _ _ (last_coeff_of_ne n x i hi)

theorem D_add_last (a : Vector k n) (x : k⸨X⸩) :
    D (a + last n x) = D a + LaurentSeries.derivative k x := by
  rw [D_add, D_last]

end
end GL3LLC.WittPolar
