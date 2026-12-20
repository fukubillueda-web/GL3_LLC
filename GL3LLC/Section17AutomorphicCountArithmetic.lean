import Mathlib.Tactic

namespace GL3LLC

/-!
# Arithmetic core of the automorphic normalized count

The manuscript's regular compact-induction count has a representation-theoretic
front end: it identifies the relevant regular blocks, their common dimension,
and the dimension of the regular-character isotypic part of the finite
quotient.  Once those three facts are available, the final count is elementary
integer arithmetic.  This file proves that arithmetic core without pretending
to construct the finite quotient or its representations.
-/

theorem automorphic_normalized_card_of_regular_block_sum
    {q m c : Nat} (hq : 1 < q) (_hm : 0 < m)
    (hblocks :
      c * (((q - 1) ^ 2 * q ^ (m - 1)) ^ 2) =
        3 * (q - 1) ^ 6 * q ^ (3 * (m - 1))) :
    c = 3 * (q - 1) ^ 2 * q ^ (m - 1) := by
  let a : Nat := q - 1
  let b : Nat := q ^ (m - 1)
  have hpow : q ^ (3 * (m - 1)) = b ^ 3 := by
    dsimp [b]
    rw [show 3 * (m - 1) = (m - 1) * 3 by ring, pow_mul]
  have hblocks' : c * (a ^ 2 * b) ^ 2 = 3 * a ^ 6 * b ^ 3 := by
    simpa [a, b, hpow] using hblocks
  have hfactor : c * (a ^ 4 * b ^ 2) =
      (3 * a ^ 2 * b) * (a ^ 4 * b ^ 2) := by
    calc
      c * (a ^ 4 * b ^ 2) = c * (a ^ 2 * b) ^ 2 := by ring
      _ = 3 * a ^ 6 * b ^ 3 := hblocks'
      _ = (3 * a ^ 2 * b) * (a ^ 4 * b ^ 2) := by ring
  have hc : c = 3 * a ^ 2 * b := by
    have ha : 0 < a := by
      dsimp [a]
      exact Nat.sub_pos_of_lt hq
    have hb : 0 < b := by
      dsimp [b]
      exact pow_pos (Nat.zero_lt_of_lt hq) _
    exact Nat.mul_right_cancel
      (mul_pos (pow_pos ha 4) (pow_pos hb 2)) hfactor
  simpa [a, b] using hc

theorem automorphic_normalized_card_of_isotypic_count
    {q m c : Nat} (hq : 1 < q) (hm : 0 < m)
    (hblocks :
      c * (((q - 1) ^ 2 * q ^ (m - 1)) ^ 2) =
        (q - 1) ^ 3 *
          ((3 * (q - 1) ^ 3 * q ^ (3 * m)) / q ^ 3)) :
    c = 3 * (q - 1) ^ 2 * q ^ (m - 1) := by
  have hquot :
      (3 * (q - 1) ^ 3 * q ^ (3 * m)) / q ^ 3 =
        3 * (q - 1) ^ 3 * q ^ (3 * (m - 1)) := by
    rw [show 3 * m = 3 + 3 * (m - 1) by omega, pow_add]
    rw [show
        3 * (q - 1) ^ 3 * (q ^ 3 * q ^ (3 * (m - 1))) =
          q ^ 3 * (3 * (q - 1) ^ 3 * q ^ (3 * (m - 1))) by ring]
    exact Nat.mul_div_cancel_left _ (pow_pos (Nat.zero_lt_of_lt hq) 3)
  apply automorphic_normalized_card_of_regular_block_sum hq hm
  calc
    c * (((q - 1) ^ 2 * q ^ (m - 1)) ^ 2) =
        (q - 1) ^ 3 *
          ((3 * (q - 1) ^ 3 * q ^ (3 * m)) / q ^ 3) := hblocks
    _ = 3 * (q - 1) ^ 6 * q ^ (3 * (m - 1)) := by
      rw [hquot]
      ring

end GL3LLC
