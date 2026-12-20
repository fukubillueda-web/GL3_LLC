import GL3LLC.LaurentConstants
import GL3LLC.FourierGaussian

/-!
# Quadratic Gaussians over an extension of the constant field

The sign of the normalized quadratic sum is fixed by the leading minus
in the Langlands convention for the multiplicative Gauss sum. Both the
quadratic character and the absolute trace character are compatible with
the lifts on the two characters in the Hasse–Davenport relation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open CubicResidueData ResidualCharThree CubicQuadraticGauss LaurentConstants

noncomputable section

/-- Hasse–Davenport lifting, Theorem 1.1, equation (1.5), p. 2 of
https://arxiv.org/pdf/1610.07817. Apply the ordinary formula to χ⁻¹.
The leading minus signs in `langlandsGaussSum` absorb the factor
(−1)^([K:k]−1) in the ordinary Gauss sum formula. -/
axiom hasseDavenportLift {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K]
    [Algebra k K] (χ : FiniteMulChar k) (ψ : FiniteAddChar k) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    langlandsGaussSum (normMulChar k K χ) (traceAddChar k K ψ) =
      langlandsGaussSum χ ψ ^ Module.finrank k K

section Lifting

variable (k K : Type) [Field k] [Fintype k] [CharP k 3] [Field K] [Fintype K] [CharP K 3]
  [Algebra k K]

private theorem odd_char (L : Type) [Field L] [CharP L 3] : ringChar L ≠ 2 := by
  rw [ringChar.eq _ 3]
  decide

/-- The norm lift is the unique nontrivial quadratic character, as
seen by evaluating both characters on a generator of Kˣ. -/
theorem norm_quadratic :
    normMulChar k K (finiteQuadraticChar k) = finiteQuadraticChar K := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have he (χ : FiniteMulChar K) (hχ : χ ≠ 1) (hs : χ g ^ 2 = 1) : χ g = -1 := by
    apply (sq_eq_one_iff.mp hs).resolve_left
    intro hh
    apply hχ
    apply MulChar.ext
    intro x
    obtain ⟨i, hi⟩ := hg x
    change g ^ i = x at hi
    rw [MulChar.one_apply x.isUnit, ← hi, Units.val_pow_eq_pow_val, map_pow, hh, one_pow]
  have hnk := (normMulChar_ne_one_iff k K _).mpr (finiteQuadraticChar_ne_one k (odd_char k))
  have hk := he (normMulChar k K (finiteQuadraticChar k)) hnk
    (finiteQuadraticChar_sq k (Algebra.norm_ne_zero_iff.mpr g.ne_zero))
  have hK := he (finiteQuadraticChar K) (finiteQuadraticChar_ne_one K (odd_char K))
    (finiteQuadraticChar_sq K g.ne_zero)
  apply MulChar.ext
  intro x
  obtain ⟨i, hi⟩ := hg x
  change g ^ i = x at hi
  rw [← hi, Units.val_pow_eq_pow_val, map_pow, map_pow, hk, hK]

/-- Transitivity of the absolute trace identifies the lifted additive
character with the prescribed one on K. -/
theorem trace_absolute :
    traceAddChar k K (absoluteTraceAddCharThree k standardPsi0) =
      absoluteTraceAddCharThree K standardPsi0 := by
  letI : Algebra (ZMod 3) k := ZMod.algebra k 3
  letI : Algebra (ZMod 3) K := ZMod.algebra K 3
  letI : IsScalarTower (ZMod 3) k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  ext x
  exact congrArg standardPsi0 (Algebra.trace_trace (R := ZMod 3) (S := k) (T := K) x)

omit [CharP k 3] [CharP K 3] in
private theorem sqrt_card :
    (Real.sqrt (Fintype.card K : ℝ) : ℂ) =
      (Real.sqrt (Fintype.card k : ℝ) : ℂ) ^ Module.finrank k K := by
  rw [Module.card_eq_pow_finrank (K := k), Nat.cast_pow, ← Complex.ofReal_pow]
  congr 1
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (Fintype.card k : ℝ) ^ Module.finrank k K by positivity),
    pow_right_comm, Real.sq_sqrt (by positivity)]

private theorem signed_gauss (b : k) (hb : b ≠ 0) :
    -G k (absoluteTraceAddCharThree k standardPsi0) b =
      (Real.sqrt (Fintype.card k : ℝ) : ℂ)⁻¹ * finiteQuadraticChar k b *
      langlandsGaussSum (finiteQuadraticChar k) (absoluteTraceAddCharThree k standardPsi0) := by
  rw [G, sum_quadratic_eq_gaussSum (odd_char k) (gaussian_psi_ne_one k) hb,
    langlandsGaussSum, (finiteQuadraticChar_isQuadratic k).inv, mul_neg, mul_assoc]

theorem gauss_lift_algebraMap (b : k) (hb : b ≠ 0) :
    -G K (absoluteTraceAddCharThree K standardPsi0) (algebraMap k K b) =
      (-G k (absoluteTraceAddCharThree k standardPsi0) b) ^ Module.finrank k K := by
  have hl := hasseDavenportLift (K := K) (finiteQuadraticChar k)
    (absoluteTraceAddCharThree k standardPsi0)
    (finiteQuadraticChar_ne_one _ (odd_char k)) (gaussian_psi_ne_one k)
  rw [norm_quadratic, trace_absolute] at hl
  have hm : finiteQuadraticChar K (algebraMap k K b) =
      finiteQuadraticChar k b ^ Module.finrank k K := by
    rw [← norm_quadratic k K, normMulChar_apply, residueNorm, Algebra.norm_algebraMap,
      map_pow]
  rw [signed_gauss K _ ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hb),
    signed_gauss k b hb, sqrt_card k K, hm, hl, mul_pow, mul_pow, inv_pow]

end Lifting

/-- The signed normalized quadratic sum on a closed fiber is the
constant-field degree power of the signed sum on the original fiber. -/
theorem gauss_lift {k K : Type} [Field k] [Finite k] [CharP k 3]
    [Field K] [Finite K] [CharP K 3] (f : k →+* K) (b : k) (hb : b ≠ 0) :
    letI := Fintype.ofFinite k
    letI := Fintype.ofFinite K
    (-G K (absoluteTraceAddCharThree K standardPsi0) (f b)) =
      (-G k (absoluteTraceAddCharThree k standardPsi0) b) ^ constDegree f := by
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite K
  letI := f.toAlgebra
  exact gauss_lift_algebraMap k K b hb

end

end GL3LLC.Fourier
