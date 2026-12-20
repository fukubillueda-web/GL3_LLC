import GL3LLC.StationaryQuadraticCoordinateBridge
import Mathlib.FieldTheory.Perfect

/-!
# The explicit normalized denominator polynomial

The formal phase in the normalized cubic stationary calculation is
`a U^(-m) + C^3`.  When `C^3` is the finite Laurent polynomial supplied by
the norm coordinates, scaling by `U^S` gives the following ordinary
power-series polynomial.  These identities do not assume a coordinate or
evaluation equality for the denominator.
-/

open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryScaledDenominatorPolynomial

open GL3LLC.StationaryFieldFormalEvaluation

/-- Scaling a finite Laurent sum whose shifted exponents are natural numbers.
This works for arbitrary finite index sets, including the empty sum. -/
theorem scaledLaurentPowerSeries_finite_sum
    {k : Type*} [Field k] {ι : Type*}
    (S : ℕ) (s : Finset ι) (e : ι → ℤ) (n : ι → ℕ) (b : ι → k)
    (hn : ∀ i ∈ s, (n i : ℤ) = (S : ℤ) + e i) :
    scaledLaurentPowerSeries S (∑ i ∈ s, HahnSeries.single (e i) (b i)) =
      ∑ i ∈ s, PowerSeries.C (b i) * (PowerSeries.X : PowerSeries k) ^ n i := by
  classical
  ext r
  rw [coeff_scaledLaurentPowerSeries]
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_single, map_sum,
    PowerSeries.coeff_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have hexp : (r : ℤ) - (S : ℤ) = e i ↔ r = n i := by
    have := hn i hi
    omega
  simp only [hexp]

/-- The exact polynomial obtained by scaling `a U^(-m)` plus the finite
norm-coordinate polynomial with cubic-spaced exponents. -/
theorem scaledLaurentPowerSeries_monomial_add_cubic_sum
    {k : Type*} [Field k]
    (m d S N : ℕ) (hm : m ≤ S) (hd : 3 * d ≤ S)
    (a : k) (b : Fin N → k) :
    scaledLaurentPowerSeries S
        (HahnSeries.single (-(m : ℤ)) a +
          ∑ i : Fin N, HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (b i)) =
      PowerSeries.C a * (PowerSeries.X : PowerSeries k) ^ (S - m) +
        ∑ i : Fin N, PowerSeries.C (b i) *
          (PowerSeries.X : PowerSeries k) ^ (S - 3 * d + 3 * i.val) := by
  classical
  ext r
  rw [coeff_scaledLaurentPowerSeries]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single,
    map_add, map_sum, PowerSeries.coeff_C_mul_X_pow]
  have hmono : (r : ℤ) - (S : ℤ) = -(m : ℤ) ↔ r = S - m := by omega
  rw [hmono]
  apply congrArg₂ (· + ·)
  · split_ifs <;> rfl
  · apply Finset.sum_congr rfl
    intro i hi
    have hexp : (r : ℤ) - (S : ℤ) = 3 * ((i.val : ℤ) - (d : ℤ)) ↔
        r = S - 3 * d + 3 * i.val := by omega
    simp only [hexp]

/-- The normalized denominator for the actual formal cubic phase, once its
cubic term has been identified with the finite norm-coordinate polynomial. -/
theorem scaledLaurentPowerSeries_phase_of_cube_eq
    {k : Type*} [Field k]
    (m d S N : ℕ) (hm : m ≤ S) (hd : 3 * d ≤ S)
    (a : k) (b : Fin N → k) (C : k⸨X⸩)
    (hC : C ^ 3 =
      ∑ i : Fin N, HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (b i)) :
    scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase (m : ℤ) a C) =
      PowerSeries.C a * (PowerSeries.X : PowerSeries k) ^ (S - m) +
        ∑ i : Fin N, PowerSeries.C (b i) *
          (PowerSeries.X : PowerSeries k) ^ (S - 3 * d + 3 * i.val) := by
  rw [GL3LLC.FormalResidue.phase, GL3LLC.FormalResidue.monomial, hC]
  exact scaledLaurentPowerSeries_monomial_add_cubic_sum m d S N hm hd a b

/-- Over a finite field of characteristic three, every coefficient of the
cubic-spaced Laurent polynomial has a cube root.  The result follows from
Mathlib's finite-field Frobenius surjectivity and its ring-homomorphism laws. -/
theorem exists_cube_eq_finite_cubic_sum
    {k : Type*} [Field k] [Finite k] [CharP k 3]
    (d N : ℕ) (b : Fin N → k) :
    ∃ C : k⸨X⸩,
      C ^ 3 =
        ∑ i : Fin N, HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (b i) := by
  classical
  have hroot : ∀ i : Fin N, ∃ x : k, x ^ 3 = b i := by
    intro i
    simpa only [frobenius_def] using surjective_frobenius k 3 (b i)
  choose c hc using hroot
  letI : CharP (k⸨X⸩) 3 :=
    CharP.of_ringHom_of_ne_zero (HahnSeries.C : k →+* k⸨X⸩) 3 (by norm_num)
  refine ⟨∑ i : Fin N, HahnSeries.single ((i.val : ℤ) - (d : ℤ)) (c i), ?_⟩
  change frobenius (k⸨X⸩) 3
      (∑ i : Fin N, HahnSeries.single ((i.val : ℤ) - (d : ℤ)) (c i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [frobenius_def, HahnSeries.single_pow, hc]

end GL3LLC.StationaryScaledDenominatorPolynomial
