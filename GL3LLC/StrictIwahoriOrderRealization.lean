import GL3LLC.StrictKappaArithmetic
import GL3LLC.MixedStrictStability
import Mathlib.Tactic

namespace GL3LLC.StrictIwahoriOrderRealization

/-!
# The common hereditary order used in strict kappa stability

The ambient object in the parameter-change argument is a (generally
noncommutative) hereditary order in a matrix algebra, together with all of
its radical powers.  It is not a characteristic-zero field, and no map from
a characteristic-zero field to a positive-characteristic finite quotient is
part of the interface below.

`ZFilteredOrder` records precisely the filtered-ring rules used in the
degree-two substitution in the proof of `lem:strict-kappa-stability`.
`CitedCommonOrderData` then records the two field embeddings, the depths of
the two parameters, and the cited parameter congruence.  Finally,
`CompatibleUniformizerPolynomial` records the coefficients of the degree at
most two polynomial defining the initial uniformizer and their individual
order depths.  In particular it does *not* contain the conclusion that its
two evaluations are congruent.

The theorem `compatible_uniformizer_polynomial_change` proves that missing
conclusion.  It is the manuscript-new filtered-order calculation.  The
subsequent root correction is separated in `PrincipalRootOrderInput`; its
only filtration hypothesis is closeness of the inverse principal root.  The
final corrected-uniformizer congruence is again a theorem.

After this order calculation, the field-local algebra and valuation steps
are supplied by the existing theorems
`MixedStrictStability.root_corrected_parameter`,
`MixedStrictStability.root_corrected_uniformizer_close`,
`MixedStrictStability.compatible_uniformizer_ratio_close`,
`MixedStrictStability.compatible_uniformizer_zpow_close`,
`MixedStrictStability.norm_quotient_depth_of_factorization`, and
`MixedStrictStability.teichScaledCoefficient_three_eq_of_character_agreement`.
The two numerical coefficient bounds are
`StrictKappaArithmetic.coefficient_depth_bounds`.
-/

/-- A decreasing `Z`-indexed multiplicative filtration on a possibly
noncommutative ring.  The additive rules are inherited from `AddSubgroup`. -/
structure ZFilteredOrder (A : Type*) [Ring A] where
  P : ℤ → AddSubgroup A
  antitone : Antitone P
  mul_mem : ∀ {r s : ℤ} {x y : A}, x ∈ P r → y ∈ P s → x * y ∈ P (r + s)

namespace ZFilteredOrder

variable {A : Type*} [Ring A] (O : ZFilteredOrder A)

theorem mem_of_le {r s : ℤ} (hrs : r ≤ s) {x : A} (hx : x ∈ O.P s) :
    x ∈ O.P r :=
  O.antitone hrs hx

theorem add_mem {r : ℤ} {x y : A} (hx : x ∈ O.P r) (hy : y ∈ O.P r) :
    x + y ∈ O.P r :=
  (O.P r).add_mem hx hy

end ZFilteredOrder

section CommonOrder

variable (F E E' A : Type*)
  [CommRing F] [Ring E] [Ring E'] [Ring A]
  [Algebra F E] [Algebra F E'] [Algebra F A]

/-- The genuinely standard common-order data used by the substitution step.

`parameter_congruence` is the cited assertion
`beta' - beta in P^(-j)`.  Neither a finite quotient, a jet equality, an
`H`-transport assertion, nor a kappa equality occurs here. -/
structure CitedCommonOrderData where
  order : ZFilteredOrder A
  leftEmbedding : E →ₐ[F] A
  rightEmbedding : E' →ₐ[F] A
  beta : E
  beta' : E'
  m : ℤ
  j : ℤ
  left_parameter_depth : leftEmbedding beta ∈ order.P (-m)
  right_parameter_depth : rightEmbedding beta' ∈ order.P (-m)
  parameter_congruence :
    rightEmbedding beta' - leftEmbedding beta ∈ order.P (-j)

/-- Evaluation of a polynomial of degree at most two, written explicitly so
that it makes sense in a noncommutative target ring.  Scalars from `F` are
central by the `Algebra F R` instance. -/
def quadraticEval (R : Type*) [Ring R] [Algebra F R]
    (a0 a1 a2 : F) (x : R) : R :=
  algebraMap F R a0 + algebraMap F R a1 * x +
    algebraMap F R a2 * (x * x)

theorem map_quadraticEval
    {R S : Type*} [Ring R] [Ring S] [Algebra F R] [Algebra F S]
    (phi : R →ₐ[F] S) (a0 a1 a2 : F) (x : R) :
    phi (quadraticEval F R a0 a1 a2 x) =
      quadraticEval F S a0 a1 a2 (phi x) := by
  simp [quadraticEval, map_add, map_mul]

/-- Explicit coefficient/order hypotheses for the compatible polynomial
`f0 = a0 + a1 X + a2 X^2` defining the initial uniformizer.

These are the filtered-order form of the manuscript assertion that every
nonzero term of `f0(beta)` has order at least one.  No comparison between the
two evaluations is a field of this structure. -/
structure CompatibleUniformizerPolynomial
    (C : CitedCommonOrderData F E E' A) where
  a0 : F
  a1 : F
  a2 : F
  constant_depth : algebraMap F A a0 ∈ C.order.P 1
  linear_coefficient_depth : algebraMap F A a1 ∈ C.order.P (C.m + 1)
  quadratic_coefficient_depth : algebraMap F A a2 ∈ C.order.P (2 * C.m + 1)

variable {F E E' A}
  [CommRing F] [Ring E] [Ring E'] [Ring A]
  [Algebra F E] [Algebra F E'] [Algebra F A]

theorem left_polynomial_value_mem_one
    (C : CitedCommonOrderData F E E' A)
    (f0 : CompatibleUniformizerPolynomial F E E' A C) :
    quadraticEval F A f0.a0 f0.a1 f0.a2 (C.leftEmbedding C.beta) ∈
      C.order.P 1 := by
  have hlinear := C.order.mul_mem f0.linear_coefficient_depth
    C.left_parameter_depth
  have hquadratic₁ := C.order.mul_mem f0.quadratic_coefficient_depth
    C.left_parameter_depth
  have hquadratic₂ := C.order.mul_mem hquadratic₁ C.left_parameter_depth
  have hlinear' :
      algebraMap F A f0.a1 * C.leftEmbedding C.beta ∈ C.order.P 1 := by
    convert hlinear using 1 <;> ring
  have hquadratic' :
      algebraMap F A f0.a2 *
          (C.leftEmbedding C.beta * C.leftEmbedding C.beta) ∈ C.order.P 1 := by
    have hdepth :
        (2 * C.m + 1 + (-C.m)) + (-C.m) = (1 : ℤ) := by ring
    rw [hdepth] at hquadratic₂
    simpa only [mul_assoc] using hquadratic₂
  exact (C.order.P 1).add_mem
    ((C.order.P 1).add_mem f0.constant_depth hlinear') hquadratic'

theorem right_polynomial_value_mem_one
    (C : CitedCommonOrderData F E E' A)
    (f0 : CompatibleUniformizerPolynomial F E E' A C) :
    quadraticEval F A f0.a0 f0.a1 f0.a2 (C.rightEmbedding C.beta') ∈
      C.order.P 1 := by
  have hlinear := C.order.mul_mem f0.linear_coefficient_depth
    C.right_parameter_depth
  have hquadratic₁ := C.order.mul_mem f0.quadratic_coefficient_depth
    C.right_parameter_depth
  have hquadratic₂ := C.order.mul_mem hquadratic₁ C.right_parameter_depth
  have hlinear' :
      algebraMap F A f0.a1 * C.rightEmbedding C.beta' ∈ C.order.P 1 := by
    convert hlinear using 1 <;> ring
  have hquadratic' :
      algebraMap F A f0.a2 *
          (C.rightEmbedding C.beta' * C.rightEmbedding C.beta') ∈
        C.order.P 1 := by
    have hdepth :
        (2 * C.m + 1 + (-C.m)) + (-C.m) = (1 : ℤ) := by ring
    rw [hdepth] at hquadratic₂
    simpa only [mul_assoc] using hquadratic₂
  exact (C.order.P 1).add_mem
    ((C.order.P 1).add_mem f0.constant_depth hlinear') hquadratic'

/-- The manuscript-new polynomial consequence in its direct depth form.

If both parameters have depth `-m`, their difference has depth `-j`, and the
three terms of `f0(beta)` have depth at least one, then substituting `beta'`
for `beta` changes `f0` by an element of `P^(m-j+1)`. -/
theorem degree_two_polynomial_change_mem
    (C : CitedCommonOrderData F E E' A)
    (f0 : CompatibleUniformizerPolynomial F E E' A C) :
    quadraticEval F A f0.a0 f0.a1 f0.a2 (C.rightEmbedding C.beta') -
        quadraticEval F A f0.a0 f0.a1 f0.a2 (C.leftEmbedding C.beta) ∈
      C.order.P (C.m - C.j + 1) := by
  let b : A := C.leftEmbedding C.beta
  let b' : A := C.rightEmbedding C.beta'
  have hlinear := C.order.mul_mem f0.linear_coefficient_depth
    C.parameter_congruence
  have hquadratic_left₁ := C.order.mul_mem
    f0.quadratic_coefficient_depth C.parameter_congruence
  have hquadratic_left₂ := C.order.mul_mem hquadratic_left₁
    C.right_parameter_depth
  have hquadratic_right₁ := C.order.mul_mem
    f0.quadratic_coefficient_depth C.left_parameter_depth
  have hquadratic_right₂ := C.order.mul_mem hquadratic_right₁
    C.parameter_congruence
  have hlinear' :
      algebraMap F A f0.a1 * (b' - b) ∈ C.order.P (C.m - C.j + 1) := by
    change algebraMap F A f0.a1 *
      (C.rightEmbedding C.beta' - C.leftEmbedding C.beta) ∈
        C.order.P (C.m - C.j + 1)
    convert hlinear using 1 <;> ring
  have hquadratic_left' :
      (algebraMap F A f0.a2 * (b' - b)) * b' ∈
        C.order.P (C.m - C.j + 1) := by
    change
      (algebraMap F A f0.a2 *
          (C.rightEmbedding C.beta' - C.leftEmbedding C.beta)) *
          C.rightEmbedding C.beta' ∈
        C.order.P (C.m - C.j + 1)
    convert hquadratic_left₂ using 1 <;> ring
  have hquadratic_right' :
      (algebraMap F A f0.a2 * b) * (b' - b) ∈
        C.order.P (C.m - C.j + 1) := by
    change
      (algebraMap F A f0.a2 * C.leftEmbedding C.beta) *
          (C.rightEmbedding C.beta' - C.leftEmbedding C.beta) ∈
        C.order.P (C.m - C.j + 1)
    convert hquadratic_right₂ using 1 <;> ring
  have hsum := (C.order.P (C.m - C.j + 1)).add_mem hlinear'
    ((C.order.P (C.m - C.j + 1)).add_mem
      hquadratic_left' hquadratic_right')
  have hid :
      quadraticEval F A f0.a0 f0.a1 f0.a2 b' -
          quadraticEval F A f0.a0 f0.a1 f0.a2 b =
        algebraMap F A f0.a1 * (b' - b) +
          ((algebraMap F A f0.a2 * (b' - b)) * b' +
            (algebraMap F A f0.a2 * b) * (b' - b)) := by
    simp only [quadraticEval]
    noncomm_ring
  rw [hid]
  exact hsum

/-- The same consequence in the notation `l = m-j` used in the manuscript. -/
theorem compatible_uniformizer_polynomial_change
    (C : CitedCommonOrderData F E E' A)
    (f0 : CompatibleUniformizerPolynomial F E E' A C)
    (l : ℤ) (hl : l = C.m - C.j) :
    quadraticEval F A f0.a0 f0.a1 f0.a2 (C.rightEmbedding C.beta') -
        quadraticEval F A f0.a0 f0.a1 f0.a2 (C.leftEmbedding C.beta) ∈
      C.order.P (l + 1) := by
  subst l
  exact degree_two_polynomial_change_mem C f0

end CommonOrder

section RootCorrection

variable (F E E' A : Type*)
  [CommRing F] [Field E] [Field E'] [Ring A]
  [Algebra F E] [Algebra F E'] [Algebra F A]

/-- The smallest common-order input left after the polynomial consequence.

The existence and principalness of `c` belong to the local root-correction
step.  At the common-order boundary only their standard realization is used:
the inverse root is `1` modulo `P^l`.  The equation defining `pi'` is purely
algebraic.  Crucially, closeness of `pi'` to `pi` is not a field here. -/
structure PrincipalRootOrderInput
    (C : CitedCommonOrderData F E E' A)
    (f0 : CompatibleUniformizerPolynomial F E E' A C)
    (l : ℤ) where
  c : E'
  pi' : E'
  corrected_uniformizer :
    pi' = quadraticEval F E' f0.a0 f0.a1 f0.a2 C.beta' / c
  inverse_root_depth :
    C.rightEmbedding (c⁻¹) - 1 ∈ C.order.P l

variable {F E E' A}
  [CommRing F] [Field E] [Field E'] [Ring A]
  [Algebra F E] [Algebra F E'] [Algebra F A]

/-- Multiplication by the inverse principal root changes the right polynomial
value only in depth `l+1`.  This proves, rather than assumes, the order part of
the root-correction step. -/
theorem root_correction_change_mem
    (C : CitedCommonOrderData F E E' A)
    (f0 : CompatibleUniformizerPolynomial F E E' A C)
    (l : ℤ) (R : PrincipalRootOrderInput F E E' A C f0 l) :
    C.rightEmbedding R.pi' -
        quadraticEval F A f0.a0 f0.a1 f0.a2
          (C.rightEmbedding C.beta') ∈ C.order.P (l + 1) := by
  let tau : A := quadraticEval F A f0.a0 f0.a1 f0.a2
    (C.rightEmbedding C.beta')
  have htau : tau ∈ C.order.P 1 := right_polynomial_value_mem_one C f0
  have hproduct := C.order.mul_mem htau R.inverse_root_depth
  have hproduct' : tau * (C.rightEmbedding (R.c⁻¹) - 1) ∈
      C.order.P (l + 1) := by
    simpa only [add_comm] using hproduct
  have hpi : C.rightEmbedding R.pi' =
      tau * C.rightEmbedding (R.c⁻¹) := by
    rw [R.corrected_uniformizer]
    simp only [div_eq_mul_inv, map_mul, map_inv₀, tau]
    rw [map_quadraticEval]
  rw [hpi]
  simpa only [mul_sub, mul_one] using hproduct'

/-- Combining the proved polynomial substitution with the proved root
correction gives the compatible-uniformizer congruence at depth `l+1`. -/
theorem corrected_uniformizer_change_mem
    (C : CitedCommonOrderData F E E' A)
    (f0 : CompatibleUniformizerPolynomial F E E' A C)
    (l : ℤ) (hl : l = C.m - C.j)
    (R : PrincipalRootOrderInput F E E' A C f0 l) :
    C.rightEmbedding R.pi' -
        quadraticEval F A f0.a0 f0.a1 f0.a2
          (C.leftEmbedding C.beta) ∈ C.order.P (l + 1) := by
  have hroot := root_correction_change_mem C f0 l R
  have hpoly := compatible_uniformizer_polynomial_change C f0 l hl
  have hsum := (C.order.P (l + 1)).add_mem hroot hpoly
  have hid :
      C.rightEmbedding R.pi' -
          quadraticEval F A f0.a0 f0.a1 f0.a2
            (C.leftEmbedding C.beta) =
        (C.rightEmbedding R.pi' -
            quadraticEval F A f0.a0 f0.a1 f0.a2
              (C.rightEmbedding C.beta')) +
          (quadraticEval F A f0.a0 f0.a1 f0.a2
              (C.rightEmbedding C.beta') -
            quadraticEval F A f0.a0 f0.a1 f0.a2
              (C.leftEmbedding C.beta)) := by
    noncomm_ring
  rw [hid]
  exact hsum

end RootCorrection

end GL3LLC.StrictIwahoriOrderRealization
