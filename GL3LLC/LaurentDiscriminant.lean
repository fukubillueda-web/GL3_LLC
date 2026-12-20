import GL3LLC.LaurentRamification
import GL3LLC.CubicQuadraticPullback
import GL3LLC.CubicInductionDeterminant

/-!
# Discriminant and Fourier square class of a cubic Laurent parameter

The multiplier in the different formula equals X³/T up to a principal
unit. In characteristic three this identifies the negative minimal
polynomial derivative with the Fourier radicand up to a square. Taking
the cubic norm and extending the resulting quadratic character back to
the cubic field preserves that square class.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.LaurentEmbedding

open HahnSeries CubicQuadraticPullback CubicDiscriminantSquareClass
open CubicDiscriminantCharacter ClassicalQuadraticNormCharacter

noncomputable section

variable {k : Type} [Field k] (T : k⸨X⸩) (hT : 0 < T.order)

private theorem euler_congr (f : k⸨X⸩) (hf : AtLeast 1 f) :
    AtLeast 2 (single 1 1 * LaurentSeries.derivative k f - f) := by
  apply AtLeast.of_coeff
  intro j hj
  rw [coeff_sub, coeff_single_mul, LaurentSupport.derivative_coeff, sub_add_cancel,
    Int.cast_sub, Int.cast_one, sub_add_cancel, one_mul]
  by_cases h : j = 1
  · rw [h, Int.cast_one, one_mul, sub_self]
  rw [hf.coeff j (by omega), mul_zero, sub_self]

/-- The coefficient derivative of the Eisenstein relation recovers its
top monomial modulo twice the order of the parameter. -/
theorem multiplier_congr :
    AtLeast (T.order * 2) (multiplier T hT * T - single T.order 1) := by
  rw [mul_comm (multiplier T hT), ← relation_eq T hT, multiplier, expansion_apply, expansion_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply AtLeast.sum
  intro i _
  have he (x : k⸨X⸩) : T * embed T hT x = embed T hT (single 1 1 * x) := by
    rw [map_mul, embed_X]
  rw [← mul_assoc, ← sub_mul, he, ← map_sub]
  exact (((euler_congr _ (relation_positive T hT i)).substitute T hT).mul
    (show AtLeast (i.val : ℤ) (single (i.val : ℤ) (1:k)) from orderTop_single_le)).weaken
      (by omega)

namespace Extension

variable [Finite k] [CharP k 3] (h3 : T.order = 3)

local notation "E" => Extension T hT
local notation "π" => uniformizer T hT
local notation "hπ" => uniformizer_isUniformizer T hT
local notation "X₀" => (single 1 1 : k⸨X⸩)
local notation "dT" => LaurentSeries.derivative k T

theorem odd_residue (k : Type) [Field k] [Finite k] [CharP k 3] :
    ringChar (ResidueField k⸨X⸩) ≠ 2 := by rw [ringChar.eq _ 3]; decide

include h3 in
theorem multiplier_square :
    ∃ s : k⸨X⸩, s ≠ 0 ∧ multiplier T hT * T = X₀ ^ 3 * s ^ 2 := by
  have hn : (single T.order 1 : k⸨X⸩) ≠ 0 := single_ne_zero one_ne_zero
  have hu : multiplier T hT * T / single T.order 1 - 1 ∈ lattice k⸨X⸩ 1 := by
    rw [show multiplier T hT * T / single T.order 1 - 1 =
        (multiplier T hT * T - single T.order 1) / single T.order 1 by rw [sub_div, div_self hn],
      div_mem_lattice_iff _ _ _ _ _ (Fourier.laurent_ord_monomial k T.order)]
    apply (Fourier.laurent_mem_lattice_iff _ _ _).mpr
    exact ((multiplier_congr T hT).weaken (s := T.order+1) (by omega)).coeff
  obtain ⟨s, hs, he⟩ := square_principal _ (odd_residue k) _ hu
  refine ⟨s, hs, ?_⟩
  rw [(div_eq_iff hn).mp he, monomial_pow, mul_comm (s ^ 2), h3]
  rfl

private theorem two_eq_neg_one (k : Type) [Field k] [Finite k] [CharP k 3] :
    (2 : k⸨X⸩) = -1 := by
  have h : (3 : k⸨X⸩) = 0 := CharP.cast_eq_zero _ 3
  exact eq_neg_of_add_eq_zero_left (by rw [← h]; ring)

include h3 in
theorem negative_different_square :
    ∃ s : k⸨X⸩, s ≠ 0 ∧
      -(multiplier T hT * dT) = X₀ * dT / (2*T) * s^2 := by
  obtain ⟨s, hs, he⟩ := multiplier_square T hT h3
  have ht := parameter_ne_zero T hT
  refine ⟨X₀ * s, mul_ne_zero (single_ne_zero one_ne_zero) hs, ?_⟩
  rw [two_eq_neg_one k, neg_one_mul]
  field_simp
  linear_combination -dT * he

include h3 in
/-- The actual discriminant of the uniformizer power basis maps to
the Fourier square class for every separable cubic parameter. -/
theorem discriminant_square_of_separable [Algebra.IsSeparable k⸨X⸩ E] :
    ∃ s : k⸨X⸩, s ≠ 0 ∧
      embed T hT (Algebra.discr k⸨X⸩
        (uniformizerPowerBasis k⸨X⸩ E (residue T hT) π hπ).basis) =
      X₀ * dT / (2*T) * s^2 := by
  let pb := uniformizerPowerBasis k⸨X⸩ E (residue T hT) π hπ
  let y := Polynomial.aeval (π : E)
    (Polynomial.derivative (minpoly k⸨X⸩ (π : E)))
  have hy : y ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⸨X⸩ (π : E)).aeval_derivative_ne_zero
      (minpoly.aeval _ _)
  have hn : (identify T hT).symm y = multiplier T hT * dT :=
    different_eq T hT (identify T hT) (algebraMap_apply T hT)
  have ho : ringChar (ResidueField E) ≠ 2 := odd_residue k
  obtain ⟨v, hv, he⟩ := norm_square k⸨X⸩ E (cubic_degree T hT h3) (residue T hT) ho y hy
  have he' := congrArg (identify T hT).symm he
  rw [algebraMap_apply, RingEquiv.symm_apply_apply, map_mul, map_pow, hn] at he'
  have hdisc : Algebra.discr k⸨X⸩ pb.basis = -Algebra.norm k⸨X⸩ y := by
    rw [Algebra.discr_powerBasis_eq_norm, cubic_degree T hT h3,
      show (-1 : k⸨X⸩) ^ (3 * (3-1) / 2 : ℕ) = -1 by norm_num, neg_one_mul]
    rfl
  obtain ⟨u, hu, hs⟩ := negative_different_square T hT h3
  refine ⟨u * (identify T hT).symm v, mul_ne_zero hu ((map_ne_zero _).mpr hv), ?_⟩
  rw [hdisc, map_neg, he', ← neg_mul, hs, mul_pow, mul_assoc]

omit [Finite k] [CharP k 3] in
theorem derivative_ne_zero_of_order_three (hd : (dT).order = 3) : dT ≠ 0 := by
  intro h
  rw [h, order_zero] at hd
  omega

variable (hd : (LaurentSeries.derivative k T).order = 3)

include h3 in
theorem discriminant_square :
    letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd)
    ∃ s : k⸨X⸩, s ≠ 0 ∧
      embed T hT (Algebra.discr k⸨X⸩
        (uniformizerPowerBasis k⸨X⸩ E (residue T hT) π hπ).basis) =
      X₀ * dT / (2*T) * s^2 := by
  letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd)
  exact discriminant_square_of_separable T hT h3

/-- The radicand on the source Laurent field after square completion. -/
def fourierRadicand : k⸨X⸩ˣ :=
  Units.mk0 (X₀ * dT / (2*T))
    (div_ne_zero (mul_ne_zero (single_ne_zero one_ne_zero)
      (derivative_ne_zero_of_order_three T hd))
      (mul_ne_zero (by rw [two_eq_neg_one k]; simp) (parameter_ne_zero T hT)))

theorem fourierRadicand_val : (fourierRadicand T hT hd : k⸨X⸩) = X₀ * dT / (2*T) := rfl

include h3 in
theorem fourierRadicand_order : (fourierRadicand T hT hd : k⸨X⸩).order = 1 := by
  have hD := derivative_ne_zero_of_order_three T hd
  have ht := parameter_ne_zero T hT
  rw [fourierRadicand_val, two_eq_neg_one k, neg_one_mul, div_eq_mul_inv,
    order_mul (mul_ne_zero (single_ne_zero one_ne_zero) hD) (inv_ne_zero (neg_ne_zero.mpr ht)),
    order_mul (single_ne_zero one_ne_zero) hD, order_single one_ne_zero, hd]
  have hi := order_zpow (-T) (neg_ne_zero.mpr ht) (-1)
  rw [zpow_neg_one, order_neg, h3] at hi
  rw [hi]
  norm_num

include h3 in
theorem discriminant_ratio_square :
    letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd)
    ∃ s : k⸨X⸩, s ≠ 0 ∧
      embed T hT (Algebra.discr k⸨X⸩
        (uniformizerPowerBasis k⸨X⸩ E (residue T hT) π hπ).basis) /
        (X₀ * dT / (2*T)) = s^2 := by
  obtain ⟨s, hs, he⟩ := discriminant_square T hT h3 hd
  exact ⟨s, hs, (div_eq_iff (fourierRadicand T hT hd).ne_zero).mpr
    (he.trans (mul_comm _ _))⟩

include h3 in
/-- The cubic discriminant character pulled back to the source Laurent
field is the quadratic norm character of the Fourier radicand. -/
theorem discriminant_compNorm :
    letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd)
    (discriminantCharacter k⸨X⸩ E (ringChar.eq _ 3) (residue T hT) π hπ).compNorm (S := E) =
      quadraticNormCharacter k⸨X⸩ (odd_residue k) (fourierRadicand T hT hd) := by
  letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd)
  let d := discriminantUnit k⸨X⸩ E (residue T hT) π hπ
  have ho : ringChar (ResidueField E) ≠ 2 := odd_residue k
  have h := compNorm k⸨X⸩ E (cubic_degree T hT h3) (residue T hT) (odd_residue k) ho d
  obtain ⟨s, hs, he⟩ := discriminant_square T hT h3 hd
  refine h.trans ?_
  exact QuadraticNormCharacterProperties.quadraticNormCharacter_eq_of_mul_sq
    k⸨X⸩ (odd_residue k) (fourierRadicand T hT hd)
    (Units.map (algebraMap k⸨X⸩ E).toMonoidHom d) s hs he

include h3 in
/-- The same calculation with the determinant definition of the
discriminant character. -/
theorem discriminantDet_compNorm :
    letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd)
    (CubicInductionConstant.discriminantDet k⸨X⸩ E).compNorm (S := E) =
      quadraticNormCharacter k⸨X⸩ (odd_residue k) (fourierRadicand T hT hd) := by
  letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd)
  rw [CubicInductionConstant.discriminantDet_eq_discriminantCharacter k⸨X⸩ E
    (ringChar.eq _ 3) (residue T hT) π hπ]
  exact discriminant_compNorm T hT h3 hd

end Extension
end
end GL3LLC.LaurentEmbedding
