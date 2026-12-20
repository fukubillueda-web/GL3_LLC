import GL3LLC.EpsilonPower

/-!
# Volume powers in the automorphic functional equation

At depth ⌊S/2⌋ + 1, the volume in thm:general-automorphic-factors converts
the functional equation's power of q to the epsilon exponent. When S is even,
the remaining factor is precisely the normalization of the residue sum.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicVolumePower

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The numerical volume factor for the j-th power of the Iwahori radical. -/
noncomputable def vol (j : ℤ) : ℂ :=
  (residueCard F : ℂ) ^ ((3 : ℂ) / 2 - 3 * (j : ℂ))

private theorem card_ne_zero : (residueCard F : ℂ) ≠ 0 := by
  letI := residueFieldFintype F
  exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ResidueField F))

theorem vol_ne_zero (j : ℤ) : vol F j ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (card_ne_zero F))

theorem vol_mul_dual (j : ℤ) : vol F j * vol F (1 - j) = 1 := by
  unfold vol
  rw [← Complex.cpow_add _ _ (card_ne_zero F), Int.cast_sub, Int.cast_one,
    show (3 : ℂ) / 2 - 3 * j + (3 / 2 - 3 * (1 - j)) = 0 by ring, Complex.cpow_zero]

theorem vol_succ (j : ℤ) : vol F (j + 1) * (residueCard F : ℂ) ^ 3 = vol F j := by
  unfold vol
  rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (card_ne_zero F)]
  congr 1
  push_cast
  ring

theorem vol_zero : vol F 0 = (Real.sqrt (residueCard F : ℝ) : ℂ) ^ 3 := by
  rw [vol, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_natCast, ← Complex.cpow_mul_nat]
  congr 1
  push_cast
  ring

/-- The common power of q in both parity cases, retaining the even normalization. -/
theorem vol_mul_power (S : ℕ) (s : ℂ) :
    vol F ((S / 2 + 1 : ℕ) : ℤ) * (residueCard F : ℂ) ^ ((S : ℂ) * (2 - s)) =
      EpsilonPower.power F (S : ℤ) s *
        (if Even S then ((Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹) ^ 3 else 1) := by
  rw [vol, ← Complex.cpow_add _ _ (card_ne_zero F), EpsilonPower.power]
  split
  · rename_i he
    rw [Nat.even_iff] at he
    have h : 2 * ((S / 2 : ℕ) : ℂ) = (S : ℂ) := by
      exact_mod_cast (show 2 * (S / 2) = S by omega)
    rw [inv_pow, ← vol_zero, vol, ← Complex.cpow_neg, ← Complex.cpow_add _ _ (card_ne_zero F)]
    congr 1
    simp only [Int.cast_natCast, Int.cast_zero]
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination -(3 / 2) * h
  · rename_i ho
    rw [Nat.even_iff] at ho
    have h : 2 * ((S / 2 : ℕ) : ℂ) + 1 = (S : ℂ) := by
      exact_mod_cast (show 2 * (S / 2) + 1 = S by omega)
    rw [mul_one]
    congr 1
    simp only [Int.cast_natCast]
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination -(3 / 2) * h

end GL3LLC.AutomorphicVolumePower
