import GL3LLC.FourierPolynomialSum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Norm of the polynomial phase sum

The Newton sums are the coefficients of a negative logarithmic derivative,
so the phase is additive on products. For the product truncated at degree N,
the correction is linear in the coefficients of either factor. In the
squared norm, changing a single coordinate therefore cancels every inner
sum except the one attached to the identity series.
-/

open LanglandsFirstMainLemma Finset
open scoped PowerSeries ComplexConjugate

namespace GL3LLC.FourierNewton

noncomputable section

variable {k : Type} [Field k] {N : ℕ}

open PowerSeries

private def terms (A : k⟦X⟧) : ℕ → k := fun i => coeff i A

private def newtonSeries (A : k⟦X⟧) : k⟦X⟧ :=
  PowerSeries.mk fun n => s (terms A) (n + 1)

/-- The recursion for the Newton sums is the coefficient identity for the
negative logarithmic derivative, written without division. -/
private theorem newtonSeries_mul (A : k⟦X⟧) (hA : constantCoeff A = 1) :
    newtonSeries A * A = -PowerSeries.derivative k A := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    map_neg, coeff_derivative]
  simp only [newtonSeries, coeff_mk, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hA,
    mul_one]
  rw [s_succ]
  have hs : (∑ i ∈ range n, s (terms A) (i + 1) * coeff (n - i) A) =
      ∑ i ∈ range n, terms A (n - i) * s (terms A) (i + 1) := by
    apply sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [hs, Nat.cast_succ]
  unfold terms
  ring

private theorem newtonSeries_product (A B : k⟦X⟧) (hA : constantCoeff A = 1)
    (hB : constantCoeff B = 1) : newtonSeries (A * B) = newtonSeries A + newtonSeries B := by
  have hAB : constantCoeff (A * B) = 1 := by rw [map_mul, hA, hB, one_mul]
  have hu : IsUnit (A * B) := isUnit_iff_constantCoeff.mpr (by rw [hAB]; exact isUnit_one)
  apply mul_right_cancel₀ hu.ne_zero
  rw [newtonSeries_mul _ hAB, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    add_mul, ← mul_assoc, newtonSeries_mul _ hA, mul_left_comm (newtonSeries B),
    newtonSeries_mul _ hB]
  ring

private theorem phase_product (f : ℕ → k) (n : ℕ) (A B : k⟦X⟧)
    (hA : constantCoeff A = 1) (hB : constantCoeff B = 1) :
    phase f (terms (A * B)) n = phase f (terms A) n + phase f (terms B) n := by
  rw [phase, phase, phase, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_add]
  apply congrArg (f (i + 1) * ·)
  simpa only [newtonSeries, map_add, coeff_mk] using
    congrArg (coeff i) (newtonSeries_product A B hA hB)

/-- A tuple supplies degrees one through N of a series with constant term
one and with all higher coefficients zero. -/
private def unitSeries (z : Fin N → k) : k⟦X⟧ :=
  PowerSeries.mk (Function.update (coeffs N z 1) (N + 1) 0)

private theorem unitSeries_constant (z : Fin N → k) : constantCoeff (unitSeries z) = 1 := by
  simp [unitSeries]

private theorem unitSeries_entry (z : Fin N → k) (i : Fin N) :
    coeff (i.val + 1) (unitSeries z) = z i := by
  rw [unitSeries, coeff_mk, Function.update_of_ne (by omega : i.val + 1 ≠ N + 1),
    coeffs_entry]

private theorem unitSeries_high (z : Fin N → k) (i : ℕ) (hi : N ≤ i) :
    coeff (i + 1) (unitSeries z) = 0 := by
  rw [unitSeries, coeff_mk]
  rcases hi.eq_or_lt with rfl | h
  · exact Function.update_self _ _ _
  rw [Function.update_of_ne (by omega : i + 1 ≠ N + 1)]
  exact coeffs_above _ _ _ (by omega)

private def prodDigits (x y : Fin N → k) (i : Fin N) : k :=
  coeff (i.val + 1) (unitSeries x * unitSeries y)

private theorem prodDigits_zero (x : Fin N → k) : prodDigits x 0 = x := by
  have h : unitSeries (0 : Fin N → k) = 1 := by
    apply PowerSeries.ext
    intro n
    rw [coeff_one]
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, unitSeries_constant, if_pos rfl]
    | succ i =>
      rw [if_neg (Nat.succ_ne_zero _)]
      by_cases hi : i < N
      · exact unitSeries_entry _ ⟨i, hi⟩
      exact unitSeries_high _ _ (by omega)
  funext i
  rw [prodDigits, h, mul_one, unitSeries_entry]

private theorem prodDigits_injective (x : Fin N → k) : Function.Injective (prodDigits x) := by
  intro y z h
  have hx : IsUnit (unitSeries x) :=
    isUnit_iff_constantCoeff.mpr (by rw [unitSeries_constant]; exact isUnit_one)
  have hd : PowerSeries.X ^ (N + 1) ∣ unitSeries y - unitSeries z := by
    rw [← hx.dvd_mul_left, mul_sub, X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    cases m with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        map_mul, map_mul, unitSeries_constant, unitSeries_constant, unitSeries_constant]
    | succ i => exact congrFun h ⟨i, by omega⟩
  funext i
  have he := X_pow_dvd_iff.mp hd (i.val + 1) (by omega)
  rwa [map_sub, sub_eq_zero, unitSeries_entry, unitSeries_entry] at he

/-- Removing degree N + 1 from the product changes the phase by its coefficient
times the top derivative coefficient. -/
private theorem truncatedPhase_prodDigits (f : ℕ → k) (x y : Fin N → k) :
    truncatedPhase N f (prodDigits x y) = truncatedPhase N f x + truncatedPhase N f y +
      ((N + 1 : ℕ) : k) * f (N + 1) * coeff (N + 1) (unitSeries x * unitSeries y) := by
  let A := unitSeries x * unitSeries y
  have he : truncatedPhase N f (prodDigits x y) =
      phase f (Function.update (terms A) (N + 1) 0) (N + 1) := by
    apply phase_truncated_congr
    intro i hi hN
    cases i with
    | zero => omega
    | succ i => exact coeffs_entry N (prodDigits x y) 1 ⟨i, by omega⟩
  have hp := (phase_last f (terms A) (N + 1)).symm
  rw [he, ← sub_eq_iff_eq_add]
  refine hp.trans ?_
  rw [phase_product f _ (unitSeries x) (unitSeries y) (unitSeries_constant _) (unitSeries_constant _)]
  have ht (z : Fin N → k) : terms (unitSeries z) = Function.update (coeffs N z 1) (N + 1) 0 :=
    funext fun i => coeff_mk i _
  rw [ht, ht, truncatedPhase, truncatedPhase]

private theorem unitSeries_shift (x : Fin N → k) (i : Fin N) (a : k) :
    unitSeries (x + Pi.single i a) =
      unitSeries x + PowerSeries.C a * PowerSeries.X ^ (i.val + 1) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, coeff_C_mul_X_pow]
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      unitSeries_constant, unitSeries_constant, if_neg (by omega), add_zero]
  | succ j =>
    by_cases hj : j < N
    · rw [unitSeries_entry _ ⟨j, hj⟩, unitSeries_entry _ ⟨j, hj⟩, Pi.add_apply, Pi.single_apply]
      simp [Fin.ext_iff]
    rw [unitSeries_high _ _ (by omega), unitSeries_high _ _ (by omega),
      if_neg (by omega), add_zero]

private theorem last_shift (x y : Fin N → k) (i : Fin N) (a : k) :
    coeff (N + 1) (unitSeries (x + Pi.single i.rev a) * unitSeries y) =
      coeff (N + 1) (unitSeries x * unitSeries y) + a * y i := by
  rw [unitSeries_shift, add_mul, map_add, mul_assoc (PowerSeries.C a),
    coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
    show N + 1 - (i.rev.val + 1) = i.val + 1 by rw [Fin.val_rev]; omega,
    unitSeries_entry]

private def variation (f : ℕ → k) (x y : Fin N → k) : k :=
  truncatedPhase N f x - truncatedPhase N f (prodDigits x y)

private theorem variation_shift (f : ℕ → k) (x y : Fin N → k) (i : Fin N) (a : k) :
    variation f (x + Pi.single i.rev a) y = variation f x y -
      (((N + 1 : ℕ) : k) * f (N + 1) * y i) * a := by
  rw [variation, variation, truncatedPhase_prodDigits, truncatedPhase_prodDigits, last_shift]
  ring

variable [Fintype k]

private theorem shift_vanish {A : Type} [AddGroup A] [Fintype A] (F : A → ℂ)
    (d : A) (a : ℂ) (ha : a ≠ 1) (h : ∀ x, F (x + d) = F x * a) :
    ∑ x, F x = 0 := by
  have hs : (∑ x, F (x + d)) = ∑ x, F x := Equiv.sum_comp (Equiv.addRight d) F
  simp_rw [h] at hs
  rw [← Finset.sum_mul] at hs
  by_contra hn
  exact ha ((mul_eq_left₀ hn).mp hs)

/-- A nonzero coefficient of the second factor pairs with the reflected
coordinate of the first. Varying this coordinate realizes every phase shift. -/
private theorem variation_vanish (f : ℕ → k) (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1)
    (hf : ((N + 1 : ℕ) : k) * f (N + 1) ≠ 0) (y : Fin N → k) (hy : y ≠ 0) :
    ∑ x : Fin N → k, Ψ (variation f x y) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  obtain ⟨b, hb⟩ := AddChar.ne_one_iff.mp hΨ
  let a := -b / (((N + 1 : ℕ) : k) * f (N + 1) * y i)
  have h (x : Fin N → k) :
      Ψ (variation f (x + Pi.single i.rev a) y) = Ψ (variation f x y) * Ψ b := by
    rw [variation_shift, show ((N + 1 : ℕ) : k) * f (N + 1) * y i * a = -b from
      mul_div_cancel₀ _ (mul_ne_zero hf hi), sub_neg_eq_add, AddChar.map_add_eq_mul]
  exact shift_vanish (fun x => Ψ (variation f x y)) (Pi.single i.rev a) (Ψ b) hb h

private theorem G_conj_G (N : ℕ) (f : ℕ → k) (Ψ : FiniteAddChar k) :
    conj (G N f Ψ) * G N f Ψ = ∑ y : Fin N → k, ∑ x : Fin N → k, Ψ (variation f x y) := by
  rw [G, map_sum, Finset.sum_mul, Finset.sum_comm (f := fun y x => Ψ (variation f x y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  let e := Equiv.ofBijective (prodDigits x)
    (Finite.injective_iff_bijective.mp (prodDigits_injective x))
  symm
  apply Fintype.sum_equiv e
  intro y
  change Ψ (variation f x y) = conj (Ψ (-truncatedPhase N f x)) *
    Ψ (-truncatedPhase N f (prodDigits x y))
  rw [variation, sub_eq_add_neg, AddChar.map_add_eq_mul,
    ← Complex.inv_eq_conj (Ψ.norm_apply _), AddChar.map_neg_eq_inv Ψ (truncatedPhase N f x), inv_inv]

/-- The squared absolute value of the polynomial factor is the number of
free normalized coefficients. -/
theorem G_norm_sq (N : ℕ) (f : ℕ → k) (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1)
    (hf : ((N + 1 : ℕ) : k) * f (N + 1) ≠ 0) :
    ‖G N f Ψ‖ ^ 2 = (Fintype.card k : ℝ) ^ N := by
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, G_conj_G,
    Finset.sum_eq_single (0 : Fin N → k)]
  · simp [variation, prodDigits_zero]
  · exact fun y _ hy => variation_vanish f Ψ hΨ hf y hy
  · simp

/-- Nonvanishing of the common factor in the polynomial ratio formula. -/
theorem G_ne_zero (N : ℕ) (f : ℕ → k) (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1)
    (hf : ((N + 1 : ℕ) : k) * f (N + 1) ≠ 0) : G N f Ψ ≠ 0 := by
  intro he
  have h := G_norm_sq N f Ψ hΨ hf
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) h.symm

end
end GL3LLC.FourierNewton
