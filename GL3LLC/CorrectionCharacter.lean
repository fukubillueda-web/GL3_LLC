import GL3LLC.FormalResidue

/-!
# Section 13 correction character

This file begins the proof of the actual correction-character construction in
Lemma `lem:correction-character-properties` of the GL3 manuscript.

Nothing here is an abstract matching hypothesis.  The lemmas below prove the
formal logarithmic-residue multiplicativity used in the manuscript definition
of `κ_β`.
-/

open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries

namespace GL3LLC.CorrectionCharacter

open GL3LLC.LaurentSupport
open GL3LLC.FormalResidue

/-- Formal identity `d log(fg) = d log f + d log g` for nonzero Laurent
series, expressed in coefficients of `dU/U`. -/
theorem logDerivative_mul
    {k : Type*} [Field k]
    (f g : k⸨X⸩) (hf : f ≠ 0) (hg : g ≠ 0) :
    logDerivative (f * g) =
      logDerivative f + logDerivative g := by
  rw [logDerivative, logDerivative, logDerivative,
    GL3LLC.LaurentSupport.derivative_mul]
  field_simp [hf, hg]
  ring

/-- The additive residue functional underlying the correction character is
additive for multiplication of nonzero lifts.  Composing its negative with
an additive character therefore gives a multiplicative character. -/
theorem residueFunctional_mul
    {k : Type*} [Field k]
    (H f g : k⸨X⸩) (hf : f ≠ 0) (hg : g ≠ 0) :
    logResidue (H * logDerivative (f * g)) =
      logResidue (H * logDerivative f) +
        logResidue (H * logDerivative g) := by
  rw [logDerivative_mul f g hf hg]
  rw [mul_add]
  rfl

/-- In characteristic three the logarithmic differential of a cube vanishes. -/
theorem logDerivative_cube_zero
    {k : Type*} [Field k] [CharP k 3]
    (f : k⸨X⸩) :
    logDerivative (f ^ 3) = 0 := by
  rw [logDerivative, GL3LLC.LaurentSupport.derivative_cube_zero]
  simp

/- A series supported on the exponents divisible by three has the same
   logarithmic-differential vanishing mechanism as an exact cube.  This is the
   formal residue statement needed once an actual base-field unit has been
   shown, in compatible truncated-DVR coordinates, to have only X^(3j)-terms. -/
theorem logDerivative_zero_of_three_supported
    {k : Type*} [Field k] [CharP k 3]
    (f : k⸨X⸩)
    (hsupp : ∀ i : ℤ, ¬ (3 : ℤ) ∣ i → f.coeff i = 0) :
    LaurentSeries.derivative k f = 0 := by
  apply HahnSeries.ext
  funext j
  rw [GL3LLC.LaurentSupport.derivative_coeff]
  by_cases hdiv : (3 : ℤ) ∣ j + 1
  · have hcast0 : ((j + 1 : ℤ) : k) = 0 :=
      (CharP.intCast_eq_zero_iff k 3 (j + 1)).2 hdiv
    have hcast : (j : k) + 1 = 0 := by
      simpa only [Int.cast_add, Int.cast_one] using hcast0
    simp [hcast]
  · have hf := hsupp (j + 1) hdiv
    simp [hf]

/-- Consequently the residue functional defining the correction character is
trivial on a lift which is a cube.  This is the formal mechanism used later
for the restriction to principal units from the base field. -/
theorem residueFunctional_cube_zero
    {k : Type*} [Field k] [CharP k 3]
    (H f : k⸨X⸩) :
    logResidue (H * logDerivative (f ^ 3)) = 0 := by
  rw [logDerivative_cube_zero, mul_zero]
  rfl

/-- Every exponent of the full coefficient
`m A^6 / (a U^{-m} D^3)` is congruent to `m` modulo three. -/
theorem residueCoefficient_coeff_zero_of_not_three_dvd_sub
    {k : Type*} [Field k] [CharP k 3]
    (m n : ℤ) (a : k) (ha : a ≠ 0)
    (A D : k⸨X⸩) (hD : D ≠ 0)
    (hn : ¬ (3 : ℤ) ∣ n - m) :
    (residueCoefficient m a A D).coeff n = 0 := by
  rw [residueCoefficient_eq_shifted_cube m a ha A D hD]
  rw [HahnSeries.coeff_single_mul]
  have hc :=
    coeff_cube_eq_zero_of_not_three_dvd (A ^ 2 / D) (n - m) hn
  rw [hc, mul_zero]

/-- Truncating to the negative part does not create new exponents: every
exponent of `H` is still congruent to `m` modulo three. -/
theorem negativeResidueCoefficient_coeff_zero_of_not_three_dvd_sub
    {k : Type*} [Field k] [CharP k 3]
    (m n : ℤ) (a : k) (ha : a ≠ 0)
    (A D : k⸨X⸩) (hD : D ≠ 0)
    (hn : ¬ (3 : ℤ) ∣ n - m) :
    (negativeResidueCoefficient m a A D).coeff n = 0 := by
  rw [negativeResidueCoefficient, HahnSeries.coeff_truncLT]
  split_ifs
  · exact residueCoefficient_coeff_zero_of_not_three_dvd_sub
      m n a ha A D hD hn
  · rfl

private theorem order_inv
    {k : Type*} [Field k] (f : k⸨X⸩) (hf : f ≠ 0) :
    f⁻¹.order = -f.order := by
  have hi : f⁻¹ ≠ 0 := inv_ne_zero hf
  have hmul := HahnSeries.order_mul hf hi
  rw [mul_inv_cancel₀ hf] at hmul
  have hone : ((1 : k⸨X⸩).order) = 0 := by simp
  rw [hone] at hmul
  omega

private theorem order_div
    {k : Type*} [Field k] (f g : k⸨X⸩)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (f / g).order = f.order - g.order := by
  rw [div_eq_mul_inv, HahnSeries.order_mul hf (inv_ne_zero hg), order_inv g hg]
  omega

/-- The order of the full coefficient is determined by the orders of the
finite jet numerator and derivative denominator.  In the manuscript these
orders are `0` and `w`, giving the pole order `n_kappa = 3w-m`. -/
theorem residueCoefficient_order
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A D : k⸨X⸩) (hA : A ≠ 0) (hD : D ≠ 0)
    (hAord : A.order = 0) (hDord : D.order = w) :
    (residueCoefficient m a A D).order = m - 3 * w := by
  rw [residueCoefficient_eq_shifted_cube m a ha A D hD]
  have hmne : (m : k) ≠ 0 := by
    intro h0
    apply hm
    exact (CharP.intCast_eq_zero_iff k 3 m).mp h0
  have hs :
      HahnSeries.single m ((m : k) * a⁻¹) ≠ (0 : k⸨X⸩) := by
    apply HahnSeries.single_ne_zero
    exact mul_ne_zero hmne (inv_ne_zero ha)
  have hquot : A ^ 2 / D ≠ (0 : k⸨X⸩) :=
    div_ne_zero (pow_ne_zero 2 hA) hD
  rw [HahnSeries.order_mul hs (pow_ne_zero 3 hquot),
    HahnSeries.order_single (mul_ne_zero hmne (inv_ne_zero ha)),
    HahnSeries.order_pow, order_div (A ^ 2) D (pow_ne_zero 2 hA) hD,
    HahnSeries.order_pow, hAord, hDord]
  simp [nsmul_eq_mul]
  ring

/-- The leading coefficient of the full residue coefficient is the manuscript
coefficient `m/(a D0^3)` when the numerator jet has leading coefficient one
and the derivative jet has leading coefficient `D0`. -/
theorem residueCoefficient_leadingCoeff
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (a D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (A D : k⸨X⸩) (hA : A ≠ 0) (hD : D ≠ 0)
    (hAlead : A.leadingCoeff = 1) (hDlead : D.leadingCoeff = D0) :
    (residueCoefficient m a A D).leadingCoeff =
      (m : k) * a⁻¹ * D0⁻¹ ^ 3 := by
  rw [residueCoefficient_eq_shifted_cube m a ha A D hD]
  let F : k⸨X⸩ := A ^ 2 / D
  have hF : F ≠ 0 := div_ne_zero (pow_ne_zero 2 hA) hD
  have hFD : F * D = A ^ 2 := by
    dsimp [F]
    field_simp
  have hleadFD := congrArg HahnSeries.leadingCoeff hFD
  rw [HahnSeries.leadingCoeff_mul F D, pow_two,
    HahnSeries.leadingCoeff_mul A A, hAlead, hDlead] at hleadFD
  have hFlead : F.leadingCoeff = D0⁻¹ := by
    apply (mul_right_cancel₀ hD0)
    rw [hleadFD]
    field_simp
  change
    (HahnSeries.single m ((m : k) * a⁻¹) * F ^ 3).leadingCoeff = _
  rw [HahnSeries.leadingCoeff_mul,
    show (F ^ 3).leadingCoeff = F.leadingCoeff ^ 3 by
      simp [pow_succ, HahnSeries.leadingCoeff_mul]]
  rw [HahnSeries.leadingCoeff_of_single, hFlead]

/-- At the actual pole, the negative truncation keeps the leading coefficient.
This is the coefficient used in the leading-unit evaluation of `kappa_beta`. -/
theorem negativeResidueCoefficient_coeff_pole
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (A D : k⸨X⸩) (hA : A ≠ 0) (hD : D ≠ 0)
    (hAord : A.order = 0) (hDord : D.order = w)
    (hAlead : A.leadingCoeff = 1) (hDlead : D.leadingCoeff = D0)
    (hpole : m - 3 * w < 0) :
    (negativeResidueCoefficient m a A D).coeff (m - 3 * w) =
      (m : k) * a⁻¹ * D0⁻¹ ^ 3 := by
  rw [negativeResidueCoefficient, HahnSeries.coeff_truncLT, if_pos hpole]
  have hord := residueCoefficient_order
    m w hm a ha A D hA hD hAord hDord
  calc
    (residueCoefficient m a A D).coeff (m - 3 * w) =
        (residueCoefficient m a A D).leadingCoeff := by
      rw [HahnSeries.leadingCoeff_eq, hord]
    _ = (m : k) * a⁻¹ * D0⁻¹ ^ 3 :=
      residueCoefficient_leadingCoeff m a D0 ha hD0 A D hA hD hAlead hDlead

/-- Consequently the negative truncation has no terms below the manuscript
pole `-n_kappa = m-3w`. -/
theorem negativeResidueCoefficient_coeff_zero_below_pole
    {k : Type*} [Field k] [CharP k 3]
    (m w n : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A D : k⸨X⸩) (hA : A ≠ 0) (hD : D ≠ 0)
    (hAord : A.order = 0) (hDord : D.order = w)
    (hn : n < m - 3 * w) :
    (negativeResidueCoefficient m a A D).coeff n = 0 := by
  rw [negativeResidueCoefficient, HahnSeries.coeff_truncLT]
  split_ifs with hneg
  · apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [residueCoefficient_order m w hm a ha A D hA hD hAord hDord]
    exact hn
  · rfl

/-- In the manuscript range `m<3w`, the negative part has exactly the pole
`m-3w=-n_kappa`, not merely a lower bound on its support. -/
theorem negativeResidueCoefficient_order
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (A D : k⸨X⸩) (hA : A ≠ 0) (hD : D ≠ 0)
    (hAord : A.order = 0) (hDord : D.order = w)
    (hAlead : A.leadingCoeff = 1) (hDlead : D.leadingCoeff = D0)
    (hpole : m - 3 * w < 0) :
    (negativeResidueCoefficient m a A D).order = m - 3 * w := by
  let H := negativeResidueCoefficient m a A D
  have hcoeff := negativeResidueCoefficient_coeff_pole
    m w hm a D0 ha hD0 A D hA hD hAord hDord hAlead hDlead hpole
  have hmne : (m : k) ≠ 0 := by
    intro h0
    apply hm
    exact (CharP.intCast_eq_zero_iff k 3 m).mp h0
  have hcne : (m : k) * a⁻¹ * D0⁻¹ ^ 3 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hmne (inv_ne_zero ha))
      (pow_ne_zero 3 (inv_ne_zero hD0))
  have hHcoeff : H.coeff (m - 3 * w) ≠ 0 := by
    dsimp [H]
    rw [hcoeff]
    exact hcne
  have hle : H.order ≤ m - 3 * w :=
    HahnSeries.order_le_of_coeff_ne_zero hHcoeff
  have hge : m - 3 * w ≤ H.order := by
    by_contra hnot
    have hlt : H.order < m - 3 * w := lt_of_not_ge hnot
    have hz := negativeResidueCoefficient_coeff_zero_below_pole
      m w H.order hm a ha A D hA hD hAord hDord hlt
    have hHne : H ≠ 0 := ne_zero_of_coeff_ne_zero hHcoeff
    exact (HahnSeries.coeff_order_ne_zero hHne) hz
  exact le_antisymm hle hge

/-- The additive exponent used in the manuscript definition of the correction
character.  The minus sign matches equation `eq:strict-kappa`. -/
noncomputable def correctionExponent
    {k : Type*} [Field k] (H y : k⸨X⸩) : k :=
  -logResidue (H * logDerivative y)

/-- Composition of the correction exponent with an additive character. -/
noncomputable def correctionValue
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H y : k⸨X⸩) : ℂˣ :=
  Psi (correctionExponent H y)

theorem correctionValue_one_of_three_supported
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ) (H f : k⸨X⸩)
    (hsupp : ∀ i : ℤ, ¬ (3 : ℤ) ∣ i → f.coeff i = 0) :
    correctionValue Psi H f = 1 := by
  unfold correctionValue correctionExponent logDerivative
  rw [logDerivative_zero_of_three_supported f hsupp]
  simp [GL3LLC.LaurentSupport.logResidue]

/-- The correction exponent is additive under multiplication of nonzero
Laurent-series lifts. -/
theorem correctionExponent_mul
    {k : Type*} [Field k]
    (H y z : k⸨X⸩) (hy : y ≠ 0) (hz : z ≠ 0) :
    correctionExponent H (y * z) =
      correctionExponent H y + correctionExponent H z := by
  rw [correctionExponent, correctionExponent, correctionExponent,
    logDerivative_mul y z hy hz]
  dsimp [logResidue]
  rw [mul_add, HahnSeries.coeff_add]
  ring

/-- Hence the actual residue prescription in `eq:strict-kappa` is
multiplicative on nonzero lifts. -/
theorem correctionValue_mul
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ)
    (H y z : k⸨X⸩) (hy : y ≠ 0) (hz : z ≠ 0) :
    correctionValue Psi H (y * z) =
      correctionValue Psi H y * correctionValue Psi H z := by
  rw [correctionValue, correctionValue, correctionValue,
    correctionExponent_mul H y z hy hz]
  exact AddChar.map_add_eq_mul Psi _ _


theorem derivative_single_general
    {k : Type*} [Field k] (n : ℤ) (z : k) :
    LaurentSeries.derivative k (HahnSeries.single n z : k⸨X⸩) =
      HahnSeries.single (n - 1) ((n : k) * z) := by
  simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
    zsmul_eq_mul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

noncomputable def principalUnit
    {k : Type*} [Field k] (n : ℤ) (z : k) : k⸨X⸩ :=
  1 + HahnSeries.single n z

theorem principalUnit_ne_zero
    {k : Type*} [Field k] (n : ℤ) (z : k) (hn : 0 < n) :
    principalUnit n z ≠ (0 : k⸨X⸩) := by
  intro h
  have hc := congrArg (fun f : k⸨X⸩ => f.coeff 0) h
  have h0n : (0 : ℤ) ≠ n := ne_of_lt hn
  simp [principalUnit, HahnSeries.coeff_single, h0n] at hc

theorem logDerivative_principalUnit
    {k : Type*} [Field k] (n : ℤ) (z : k) (hn : 0 < n) :
    logDerivative (principalUnit n z) =
      HahnSeries.single n ((n : k) * z) / principalUnit n z := by
  rw [logDerivative]
  have hder1 :
      LaurentSeries.derivative k (1 : k⸨X⸩) = 0 := by
    simpa using GL3LLC.LaurentSupport.derivative_natCast_zero (k := k) 1
  have hder :
      LaurentSeries.derivative k (principalUnit n z) =
        HahnSeries.single (n - 1) ((n : k) * z) := by
    rw [principalUnit, map_add, hder1,
      derivative_single_general, zero_add]
  rw [hder, div_eq_mul_inv, HahnSeries.single_mul_single]
  norm_num
  rfl

theorem principalUnit_order
    {k : Type*} [Field k] (n : ℤ) (z : k) (hn : 0 < n) :
    (principalUnit n z).order = 0 := by
  by_cases hz : z = 0
  · simp [principalUnit, hz]
  · have hs : (HahnSeries.single n z : k⸨X⸩) ≠ 0 :=
      HahnSeries.single_ne_zero hz
    have hy : principalUnit n z ≠ (0 : k⸨X⸩) :=
      principalUnit_ne_zero n z hn
    have hlt : (1 : k⸨X⸩).orderTop <
        (HahnSeries.single n z : k⸨X⸩).orderTop := by
      calc
        (1 : k⸨X⸩).orderTop = ((0 : ℤ) : WithTop ℤ) := by simp
        _ < (n : WithTop ℤ) := WithTop.coe_lt_coe.mpr hn
        _ = (HahnSeries.single n z : k⸨X⸩).orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs,
            HahnSeries.order_single hz]
    have hadd := HahnSeries.orderTop_add_eq_left hlt
    apply WithTop.coe_eq_coe.mp
    calc
      ((principalUnit n z).order : WithTop ℤ) =
          (principalUnit n z).orderTop :=
        HahnSeries.order_eq_orderTop_of_ne_zero hy
      _ = (1 : k⸨X⸩).orderTop := by
        simpa [principalUnit] using hadd
      _ = ((0 : ℤ) : WithTop ℤ) := by simp

theorem principalUnit_leadingCoeff
    {k : Type*} [Field k] (n : ℤ) (z : k) (hn : 0 < n) :
    (principalUnit n z).leadingCoeff = 1 := by
  rw [HahnSeries.leadingCoeff_eq, principalUnit_order n z hn]
  have h0n : (0 : ℤ) ≠ n := ne_of_lt hn
  simp [principalUnit, h0n]

theorem logDerivative_principalUnit_order_leading
    {k : Type*} [Field k]
    (n : ℤ) (z : k) (hn : 0 < n) (hz : z ≠ 0)
    (hncast : (n : k) ≠ 0) :
    (logDerivative (principalUnit n z)).order = n ∧
      (logDerivative (principalUnit n z)).leadingCoeff = (n : k) * z := by
  let y := principalUnit n z
  let c : k := (n : k) * z
  have hy : y ≠ (0 : k⸨X⸩) := principalUnit_ne_zero n z hn
  have hyord : y.order = 0 := principalUnit_order n z hn
  have hylead : y.leadingCoeff = 1 := principalUnit_leadingCoeff n z hn
  have hc : c ≠ 0 := mul_ne_zero hncast hz
  let L : k⸨X⸩ := HahnSeries.single n c / y
  have hs : (HahnSeries.single n c : k⸨X⸩) ≠ 0 := HahnSeries.single_ne_zero hc
  have hL : L ≠ 0 := div_ne_zero hs hy
  have hLord : L.order = n := by
    dsimp [L]
    rw [order_div _ _ hs hy, HahnSeries.order_single hc, hyord, sub_zero]
  have hLy : L * y = HahnSeries.single n c := by
    dsimp [L]
    field_simp
  have hlead := congrArg HahnSeries.leadingCoeff hLy
  rw [HahnSeries.leadingCoeff_mul L y, hylead, mul_one,
    HahnSeries.leadingCoeff_of_single] at hlead
  have hlog : logDerivative y = L := by
    dsimp [L, y, c]
    exact logDerivative_principalUnit n z hn
  rw [hlog]
  exact ⟨hLord, hlead⟩

/-- If `H` has pole exactly `-n`, the correction exponent on the leading
principal unit is determined by the two leading coefficients. -/
theorem correctionExponent_principalUnit
    {k : Type*} [Field k]
    (H : k⸨X⸩) (n : ℤ) (z h0 : k)
    (hn : 0 < n) (hz : z ≠ 0) (hncast : (n : k) ≠ 0)
    (hHord : H.order = -n) (hHlead : H.leadingCoeff = h0) :
    correctionExponent H (principalUnit n z) =
      -((n : k) * z * h0) := by
  obtain ⟨hLord, hLlead⟩ :=
    logDerivative_principalUnit_order_leading n z hn hz hncast
  rw [correctionExponent]
  change -((H * logDerivative (principalUnit n z)).coeff 0) = _
  have hsum : H.order + (logDerivative (principalUnit n z)).order = 0 := by
    rw [hHord, hLord]
    omega
  rw [← hsum, HahnSeries.coeff_mul_order_add_order, hHlead, hLlead]
  ring

/-- Specialization to the correction coefficient of the manuscript. -/
theorem correctionExponent_residueCoefficient_leadingUnit
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (A D : k⸨X⸩) (hA : A ≠ 0) (hD : D ≠ 0)
    (hAord : A.order = 0) (hDord : D.order = w)
    (hAlead : A.leadingCoeff = 1) (hDlead : D.leadingCoeff = D0)
    (hpole : m - 3 * w < 0) (z : k) :
    correctionExponent (negativeResidueCoefficient m a A D)
        (principalUnit (3 * w - m) z) =
      z / (a * D0 ^ 3) := by
  by_cases hz : z = 0
  · subst z
    have hder1 : LaurentSeries.derivative k (1 : k⸨X⸩) = 0 := by
      simpa using GL3LLC.LaurentSupport.derivative_natCast_zero (k := k) 1
    have hlog1 : logDerivative (1 : k⸨X⸩) = 0 := by
      rw [logDerivative, hder1]
      simp
    simp [principalUnit, correctionExponent, hlog1]
    rfl
  · let n : ℤ := 3 * w - m
    let H : k⸨X⸩ := negativeResidueCoefficient m a A D
    have hn : 0 < n := by dsimp [n]; omega
    have hmcast : (m : k) ≠ 0 := by
      intro h0
      apply hm
      exact (CharP.intCast_eq_zero_iff k 3 m).mp h0
    have hncast_eq : (n : k) = -(m : k) := by
      dsimp [n]
      push_cast
      have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
      linear_combination w * h3
    have hncast : (n : k) ≠ 0 := by
      rw [hncast_eq]
      exact neg_ne_zero.mpr hmcast
    have hHord : H.order = -n := by
      dsimp [H, n]
      rw [negativeResidueCoefficient_order
        m w hm a D0 ha hD0 A D hA hD hAord hDord hAlead hDlead hpole]
      ring
    have hHlead : H.leadingCoeff = (m : k) * a⁻¹ * D0⁻¹ ^ 3 := by
      rw [HahnSeries.leadingCoeff_eq, hHord]
      have hp : -n = m - 3 * w := by dsimp [n]; ring
      rw [hp]
      exact negativeResidueCoefficient_coeff_pole
        m w hm a D0 ha hD0 A D hA hD hAord hDord hAlead hDlead hpole
    have hgen := correctionExponent_principalUnit H n z
      ((m : k) * a⁻¹ * D0⁻¹ ^ 3) hn hz hncast hHord hHlead
    change correctionExponent H (principalUnit n z) = _
    rw [hgen, hncast_eq]
    have hm2 : (m : k) ^ 2 = 1 :=
      GL3LLC.LaurentSupport.intCast_sq_eq_one_of_not_three_dvd m hm
    field_simp [ha, hD0]
    rw [hm2]


noncomputable def eulerDerivative {k : Type*} [Field k] (f : k⸨X⸩) : k⸨X⸩ :=
  HahnSeries.single 1 1 * LaurentSeries.derivative k f

@[simp] theorem coeff_eulerDerivative
    {k : Type*} [Field k] (f : k⸨X⸩) (j : ℤ) :
    (eulerDerivative f).coeff j = (j : k) * f.coeff j := by
  rw [eulerDerivative, HahnSeries.coeff_single_mul, derivative_coeff]
  norm_num

/-- The Euler derivative U d/dU never creates a lower exponent. -/
theorem order_le_eulerDerivative_order_of_ne_zero
    {k : Type*} [Field k] (f : k⸨X⸩)
    (hE : eulerDerivative f ≠ 0) :
    f.order ≤ (eulerDerivative f).order := by
  have hc : (eulerDerivative f).coeff (eulerDerivative f).order ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr hE
  rw [coeff_eulerDerivative] at hc
  have hfcoeff : f.coeff (eulerDerivative f).order ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hc
    exact hc rfl
  exact HahnSeries.order_le_of_coeff_ne_zero hfcoeff

/-- A series congruent to 1 modulo positive degree has order zero. -/
theorem one_add_order_zero_of_order_pos
    {k : Type*} [Field k] (t : k⸨X⸩) (ht : 0 < t.order) :
    (1 + t).order = 0 := by
  have ht0 : t ≠ 0 := by
    intro h
    subst t
    simp at ht
  have hsum : 1 + t ≠ (0 : k⸨X⸩) := by
    intro h
    have hord := congrArg (fun f : k⸨X⸩ => f.order) (eq_neg_of_add_eq_zero_left h)
    have hneg : (-t).order = t.order := by simp
    simp [hneg] at hord
    omega
  have hlt : (1 : k⸨X⸩).orderTop < t.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (one_ne_zero),
      ← HahnSeries.order_eq_orderTop_of_ne_zero ht0]
    exact WithTop.coe_lt_coe.mpr (by simpa using ht)
  have hadd := HahnSeries.orderTop_add_eq_left hlt
  apply WithTop.coe_eq_coe.mp
  calc
    ((1 + t).order : WithTop ℤ) = (1 + t).orderTop :=
      HahnSeries.order_eq_orderTop_of_ne_zero hsum
    _ = (1 : k⸨X⸩).orderTop := hadd
    _ = ((0 : ℤ) : WithTop ℤ) := by simp

/-- For y=1+t, logDerivative y is the Euler derivative of t divided by y. -/
theorem logDerivative_one_add
    {k : Type*} [Field k] (t : k⸨X⸩) :
    logDerivative (1 + t) = eulerDerivative t / (1 + t) := by
  rw [logDerivative, eulerDerivative]
  have hder1 : LaurentSeries.derivative k (1 : k⸨X⸩) = 0 := by
    simpa using GL3LLC.LaurentSupport.derivative_natCast_zero (k := k) 1
  rw [map_add, hder1, zero_add]

/-- If t starts after degree n, then dlog(1+t) either vanishes or also starts
after degree n. -/
theorem logDerivative_one_add_zero_or_order_gt
    {k : Type*} [Field k] (t : k⸨X⸩) (n : ℤ)
    (ht : n < t.order) (hn : 0 ≤ n) :
    logDerivative (1 + t) = 0 ∨
      n < (logDerivative (1 + t)).order := by
  have htpos : 0 < t.order := lt_of_le_of_lt hn ht
  have hyord : (1 + t).order = 0 := one_add_order_zero_of_order_pos t htpos
  rw [logDerivative_one_add]
  by_cases hE : eulerDerivative t = 0
  · left
    simp [hE]
  · right
    have hy : 1 + t ≠ (0 : k⸨X⸩) := by
      intro h
      have ht0 : t.coeff (0 : ℤ) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order htpos
      have hc := congrArg (fun f : k⸨X⸩ => f.coeff (0 : ℤ)) h
      simp [ht0] at hc
    have hord : (eulerDerivative t / (1 + t)).order =
        (eulerDerivative t).order := by
      rw [order_div _ _ hE hy, hyord, sub_zero]
    rw [hord]
    exact lt_of_lt_of_le ht (order_le_eulerDerivative_order_of_ne_zero t hE)

/-- A residue functional with pole n is insensitive to multiplicative errors
starting strictly after degree n. -/
theorem correctionExponent_one_add_zero_of_order_gt
    {k : Type*} [Field k]
    (H t : k⸨X⸩) (n : ℤ)
    (hn : 0 ≤ n) (hH : H ≠ 0) (hHord : H.order = -n)
    (ht : n < t.order) :
    correctionExponent H (1 + t) = 0 := by
  rcases logDerivative_one_add_zero_or_order_gt t n ht hn with hL0 | hL
  · rw [correctionExponent, hL0, mul_zero]
    simp [logResidue]
  · have hLne : logDerivative (1 + t) ≠ 0 := by
      intro hz
      rw [hz] at hL
      simp at hL
      omega
    have hprod : 0 < (H * logDerivative (1 + t)).order := by
      rw [HahnSeries.order_mul hH hLne, hHord]
      omega
    rw [correctionExponent]
    change -((H * logDerivative (1 + t)).coeff 0) = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order hprod]
    simp

/-- The correction exponent depends only on a unit lift modulo terms of order
strictly greater than the pole.  This is the Laurent-series form of the
lift-independence assertion in the correction-character lemma. -/
theorem correctionExponent_eq_of_sub_order_gt
    {k : Type*} [Field k]
    (H y₁ y₂ : k⸨X⸩) (n : ℤ)
    (hn : 0 ≤ n) (hH : H ≠ 0) (hHord : H.order = -n)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₁ord : y₁.order = 0)
    (hclose : y₁ = y₂ ∨ n < (y₂ - y₁).order) :
    correctionExponent H y₂ = correctionExponent H y₁ := by
  rcases hclose with hEq | hclose
  · rw [hEq]
  · have hdiff : y₂ - y₁ ≠ 0 := by
      intro hz
      have : y₂ = y₁ := sub_eq_zero.mp hz
      subst y₂
      simp at hclose
      omega
    let t : k⸨X⸩ := y₂ / y₁ - 1
    have htEq : t = (y₂ - y₁) / y₁ := by
      dsimp [t]
      field_simp [hy₁]
    have htord : t.order = (y₂ - y₁).order := by
      rw [htEq, order_div _ _ hdiff hy₁, hy₁ord, sub_zero]
    have ht : n < t.order := by rw [htord]; exact hclose
    have htpos : 0 < t.order := lt_of_le_of_lt hn ht
    have hone : 1 + t ≠ (0 : k⸨X⸩) := by
      intro hz
      have ht0 : t.coeff (0 : ℤ) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order htpos
      have hc := congrArg (fun f : k⸨X⸩ => f.coeff (0 : ℤ)) hz
      simp [ht0] at hc
    have hfactor : y₂ = y₁ * (1 + t) := by
      dsimp [t]
      field_simp [hy₁]
      ring
    rw [hfactor, correctionExponent_mul H y₁ (1 + t) hy₁ hone,
      correctionExponent_one_add_zero_of_order_gt H t n hn hH hHord ht,
      add_zero]


/-- Passing from the additive correction exponent to the additive character
preserves the leading-unit formula. -/
theorem correctionValue_residueCoefficient_leadingUnit
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ)
    (m w : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (A D : k⸨X⸩) (hA : A ≠ 0) (hD : D ≠ 0)
    (hAord : A.order = 0) (hDord : D.order = w)
    (hAlead : A.leadingCoeff = 1) (hDlead : D.leadingCoeff = D0)
    (hpole : m - 3 * w < 0) (z : k) :
    correctionValue Psi (negativeResidueCoefficient m a A D)
        (principalUnit (3 * w - m) z) =
      Psi (z / (a * D0 ^ 3)) := by
  rw [correctionValue,
    correctionExponent_residueCoefficient_leadingUnit
      m w hm a D0 ha hD0 A D hA hD hAord hDord hAlead hDlead hpole z]

/-- A correction character with pole n is trivial on every formal principal
unit whose error begins strictly after degree n. -/
theorem correctionValue_one_add_eq_one_of_order_gt
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H t : k⸨X⸩) (n : ℤ)
    (hn : 0 ≤ n) (hH : H ≠ 0) (hHord : H.order = -n)
    (ht : n < t.order) :
    correctionValue Psi H (1 + t) = 1 := by
  rw [correctionValue,
    correctionExponent_one_add_zero_of_order_gt H t n hn hH hHord ht]
  simp

/-- A nontrivial additive character is nontrivial on some scalar. -/
theorem exists_addChar_ne_one
    {k : Type*} [Field k] (Psi : AddChar k ℂˣ) (hPsi : Psi ≠ 1) :
    ∃ x : k, Psi x ≠ 1 := by
  by_contra h
  apply hPsi
  ext x
  simp only [not_exists, not_ne_iff] at h
  simpa using h x

/-- The formal correction character has exact depth n_kappa=3w-m: it is
trivial above that depth and nontrivial on a leading unit at exactly that
depth. -/
theorem correctionValue_exact_depth
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ) (hPsi : Psi ≠ 1)
    (m w : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (A D : k⸨X⸩) (hA : A ≠ 0) (hD : D ≠ 0)
    (hAord : A.order = 0) (hDord : D.order = w)
    (hAlead : A.leadingCoeff = 1) (hDlead : D.leadingCoeff = D0)
    (hpole : m - 3 * w < 0) :
    (∃ z : k,
      correctionValue Psi (negativeResidueCoefficient m a A D)
        (principalUnit (3 * w - m) z) ≠ 1) ∧
    (∀ t : k⸨X⸩, 3 * w - m < t.order →
      correctionValue Psi (negativeResidueCoefficient m a A D) (1 + t) = 1) := by
  let n : ℤ := 3 * w - m
  let H : k⸨X⸩ := negativeResidueCoefficient m a A D
  have hn : 0 ≤ n := by dsimp [n]; omega
  have hHord : H.order = -n := by
    dsimp [H, n]
    rw [negativeResidueCoefficient_order
      m w hm a D0 ha hD0 A D hA hD hAord hDord hAlead hDlead hpole]
    ring
  have hH : H ≠ 0 := by
    intro h0
    rw [h0] at hHord
    simp at hHord
    have hnpos : 0 < n := by dsimp [n]; omega
    omega
  constructor
  · obtain ⟨x, hx⟩ := exists_addChar_ne_one Psi hPsi
    let c : k := a * D0 ^ 3
    have hc : c ≠ 0 := mul_ne_zero ha (pow_ne_zero 3 hD0)
    let z : k := x * c
    refine ⟨z, ?_⟩
    rw [correctionValue_residueCoefficient_leadingUnit
      Psi m w hm a D0 ha hD0 A D hA hD hAord hDord hAlead hDlead hpole z]
    have hzdiv : z / (a * D0 ^ 3) = x := by
      dsimp [z, c]
      field_simp [ha, hD0]
    rw [hzdiv]
    exact hx
  · intro t ht
    change correctionValue Psi H (1 + t) = 1
    apply correctionValue_one_add_eq_one_of_order_gt Psi H t n hn hH hHord
    exact ht


/-- The logarithmic derivative of a nonzero Laurent monomial is its exponent. -/
theorem logDerivative_single
    {k : Type*} [Field k] (r : ℤ) (c : k) (hc : c ≠ 0) :
    logDerivative (HahnSeries.single r c : k⸨X⸩) =
      HahnSeries.single 0 (r : k) := by
  rw [logDerivative, derivative_single_general,
    HahnSeries.single_mul_single, HahnSeries.single_div_single]
  ext j
  simp [hc, div_eq_mul_inv]

/-- Since the correction coefficient is its negative truncation, it has zero
constant coefficient. -/
theorem negativeResidueCoefficient_coeff_zero
    {k : Type*} [Field k]
    (m : ℤ) (a : k) (A D : k⸨X⸩) :
    (negativeResidueCoefficient m a A D).coeff 0 = 0 := by
  simp [negativeResidueCoefficient, HahnSeries.coeff_truncLT]

/-- The correction residue is trivial on every nonzero Laurent monomial. -/
theorem correctionExponent_single_zero
    {k : Type*} [Field k]
    (m r : ℤ) (a c : k) (hc : c ≠ 0) (A D : k⸨X⸩) :
    correctionExponent (negativeResidueCoefficient m a A D)
        (HahnSeries.single r c) = 0 := by
  rw [correctionExponent, logDerivative_single r c hc]
  change -((negativeResidueCoefficient m a A D *
    HahnSeries.single 0 (r : k)).coeff 0) = 0
  rw [HahnSeries.coeff_mul_single_zero,
    negativeResidueCoefficient_coeff_zero, zero_mul, neg_zero]

/-- Thus the character value itself is one on all monomials, including the
uniformizer, Teichmueller constants, and beta=a U^{-m}. -/
theorem correctionValue_single_one
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ)
    (m r : ℤ) (a c : k) (hc : c ≠ 0) (A D : k⸨X⸩) :
    correctionValue Psi (negativeResidueCoefficient m a A D)
        (HahnSeries.single r c) = 1 := by
  rw [correctionValue,
    correctionExponent_single_zero m r a c hc A D]
  simp

/-- In particular the formal beta monomial has correction value one. -/
theorem correctionValue_beta_one
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ)
    (m : ℤ) (a : k) (ha : a ≠ 0) (A D : k⸨X⸩) :
    correctionValue Psi (negativeResidueCoefficient m a A D)
        (HahnSeries.single (-m) a) = 1 := by
  exact correctionValue_single_one Psi m (-m) a a ha A D


/-- The correction exponent vanishes on exact cubes in characteristic three. -/
theorem correctionExponent_cube_zero
    {k : Type*} [Field k] [CharP k 3]
    (H f : k⸨X⸩) :
    correctionExponent H (f ^ 3) = 0 := by
  rw [correctionExponent, logDerivative_cube_zero, mul_zero]
  simp [logResidue]

/-- Hence the correction value is one on exact cubes. -/
theorem correctionValue_cube_one
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ) (H f : k⸨X⸩) :
    correctionValue Psi H (f ^ 3) = 1 := by
  rw [correctionValue, correctionExponent_cube_zero H f]
  simp

/-- More generally, if a unit agrees with a cube beyond the pole of H, its
correction value is one. This is the exact formal mechanism used for U_F^1. -/
theorem correctionValue_one_of_close_to_cube
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ) (H f y : k⸨X⸩) (n : ℤ)
    (hn : 0 ≤ n) (hH : H ≠ 0) (hHord : H.order = -n)
    (hf : f ≠ 0) (hy : y ≠ 0) (hford : f.order = 0)
    (hclose : f ^ 3 = y ∨ n < (y - f ^ 3).order) :
    correctionValue Psi H y = 1 := by
  have hf3 : f ^ 3 ≠ (0 : k⸨X⸩) := pow_ne_zero 3 hf
  have hf3ord : (f ^ 3).order = 0 := by
    rw [HahnSeries.order_pow, hford]
    simp
  have heq := correctionExponent_eq_of_sub_order_gt
    H (f ^ 3) y n hn hH hHord hf3 hy hf3ord hclose
  rw [correctionValue, heq, correctionExponent_cube_zero H f]
  simp


noncomputable def finiteJet {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k) : k⸨X⸩ :=
  ∑ i : Fin (R + 1), HahnSeries.single (i.1 : ℤ) (c i)

@[simp] theorem finiteJet_coeff_zero
    {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k) :
    (finiteJet R c).coeff 0 = c ⟨0, Nat.zero_lt_succ R⟩ := by
  classical
  let i0 : Fin (R + 1) := ⟨0, Nat.zero_lt_succ R⟩
  simp only [finiteJet, HahnSeries.coeff_sum, HahnSeries.coeff_single]
  rw [Finset.sum_eq_single i0]
  · simp [i0]
  · intro b hb hbi
    have hbval : b.1 ≠ 0 := by
      intro hb0
      apply hbi
      apply Fin.ext
      simpa [i0] using hb0
    have hbcast : (0 : ℤ) ≠ (b.1 : ℤ) := by
      exact_mod_cast hbval.symm
    simp [hbcast]
  · simp

/-- A finite jet with nonzero constant coefficient has Laurent order zero. -/
theorem finiteJet_order_zero
    {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k)
    (hc0 : c ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    (finiteJet R c).order = 0 := by
  have hc : (finiteJet R c).coeff 0 ≠ 0 := by
    rw [finiteJet_coeff_zero]
    exact hc0
  have hle : (finiteJet R c).order ≤ 0 :=
    HahnSeries.order_le_of_coeff_ne_zero hc
  have hge : 0 ≤ (finiteJet R c).order := by
    by_contra hnot
    have hlt : (finiteJet R c).order < 0 := lt_of_not_ge hnot
    have hcoeff : (finiteJet R c).coeff (finiteJet R c).order ≠ 0 :=
      HahnSeries.coeff_order_eq_zero.not.mpr (ne_zero_of_coeff_ne_zero hc)
    have hne : ∀ i : Fin (R + 1),
        (finiteJet R c).order ≠ (i.1 : ℤ) := by
      intro i hi
      have hi0 : (0 : ℤ) ≤ (i.1 : ℤ) := by omega
      omega
    have hz : (finiteJet R c).coeff (finiteJet R c).order = 0 := by
      rw [finiteJet, HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [HahnSeries.coeff_single]
      split_ifs with heq
      · have hordneg :
          (HahnSeries.order
            (∑ j : Fin (R + 1), HahnSeries.single (j.1 : ℤ) (c j))) < 0 := by
          simpa [finiteJet] using hlt
        have hi0 : (0 : ℤ) ≤ (i.1 : ℤ) := by omega
        omega
      · rfl
    exact hcoeff hz
  exact le_antisymm hle hge

/-- Its leading coefficient is its constant coefficient. -/
theorem finiteJet_leadingCoeff
    {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k)
    (hc0 : c ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    (finiteJet R c).leadingCoeff = c ⟨0, Nat.zero_lt_succ R⟩ := by
  rw [HahnSeries.leadingCoeff_eq, finiteJet_order_zero R c hc0,
    finiteJet_coeff_zero]

noncomputable def shiftedFiniteJet {k : Type*} [Field k]
    (w : ℤ) (R : Nat) (c : Fin (R + 1) → k) : k⸨X⸩ :=
  HahnSeries.single w 1 * finiteJet R c

/-- The derivative jet D(U)=U^w(D0+D1 U+...) has order w. -/
theorem shiftedFiniteJet_order
    {k : Type*} [Field k]
    (w : ℤ) (R : Nat) (c : Fin (R + 1) → k)
    (hc0 : c ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    (shiftedFiniteJet w R c).order = w := by
  have hF : finiteJet R c ≠ (0 : k⸨X⸩) := by
    apply ne_zero_of_coeff_ne_zero
    rw [finiteJet_coeff_zero]
    exact hc0
  rw [shiftedFiniteJet,
    HahnSeries.order_mul (HahnSeries.single_ne_zero (by norm_num)) hF,
    HahnSeries.order_single (by norm_num), finiteJet_order_zero R c hc0]
  simp

/-- Its leading coefficient is D0. -/
theorem shiftedFiniteJet_leadingCoeff
    {k : Type*} [Field k]
    (w : ℤ) (R : Nat) (c : Fin (R + 1) → k)
    (hc0 : c ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    (shiftedFiniteJet w R c).leadingCoeff = c ⟨0, Nat.zero_lt_succ R⟩ := by
  rw [shiftedFiniteJet, HahnSeries.leadingCoeff_mul,
    HahnSeries.leadingCoeff_of_single, one_mul,
    finiteJet_leadingCoeff R c hc0]


noncomputable def dilatedFiniteJet {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k) : k⸨X⸩ :=
  ∑ i : Fin (R + 1), HahnSeries.single (3 * (i.1 : ℤ)) (c i)

/-- This is exactly W(U^3) for the finite jet W(T). -/
@[simp] theorem dilatedFiniteJet_coeff_zero
    {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k) :
    (dilatedFiniteJet R c).coeff 0 = c ⟨0, Nat.zero_lt_succ R⟩ := by
  classical
  let i0 : Fin (R + 1) := ⟨0, Nat.zero_lt_succ R⟩
  simp only [dilatedFiniteJet, HahnSeries.coeff_sum, HahnSeries.coeff_single]
  rw [Finset.sum_eq_single i0]
  · simp [i0]
  · intro b hb hbi
    have hbval : b.1 ≠ 0 := by
      intro hb0
      apply hbi
      apply Fin.ext
      simpa [i0] using hb0
    have hbcast : (0 : ℤ) ≠ 3 * (b.1 : ℤ) := by omega
    simp [hbcast]
  · simp

/-- W(U^3) has order zero when W0 is nonzero. -/
theorem dilatedFiniteJet_order_zero
    {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k)
    (hc0 : c ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    (dilatedFiniteJet R c).order = 0 := by
  have hc : (dilatedFiniteJet R c).coeff 0 ≠ 0 := by
    rw [dilatedFiniteJet_coeff_zero]
    exact hc0
  have hle : (dilatedFiniteJet R c).order ≤ 0 :=
    HahnSeries.order_le_of_coeff_ne_zero hc
  have hge : 0 ≤ (dilatedFiniteJet R c).order := by
    by_contra hnot
    have hlt : (dilatedFiniteJet R c).order < 0 := lt_of_not_ge hnot
    have hcoeff :
        (dilatedFiniteJet R c).coeff (dilatedFiniteJet R c).order ≠ 0 :=
      HahnSeries.coeff_order_eq_zero.not.mpr (ne_zero_of_coeff_ne_zero hc)
    have hz :
        (dilatedFiniteJet R c).coeff (dilatedFiniteJet R c).order = 0 := by
      rw [dilatedFiniteJet, HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [HahnSeries.coeff_single]
      split_ifs with heq
      · have hordneg :
          (HahnSeries.order
            (∑ j : Fin (R + 1),
              HahnSeries.single (3 * (j.1 : ℤ)) (c j))) < 0 := by
          simpa [dilatedFiniteJet] using hlt
        have hi0 : (0 : ℤ) ≤ 3 * (i.1 : ℤ) := by omega
        omega
      · rfl
    exact hcoeff hz
  exact le_antisymm hle hge

/-- Its leading coefficient is W0. -/
theorem dilatedFiniteJet_leadingCoeff
    {k : Type*} [Field k]
    (R : Nat) (c : Fin (R + 1) → k)
    (hc0 : c ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    (dilatedFiniteJet R c).leadingCoeff = c ⟨0, Nat.zero_lt_succ R⟩ := by
  rw [HahnSeries.leadingCoeff_eq, dilatedFiniteJet_order_zero R c hc0,
    dilatedFiniteJet_coeff_zero]

/-- The literal coefficient appearing in equation finite-character-series:
    m W(U^3)^2 / (a U^{-m} D(U)^3). -/
noncomputable def actualCorrectionCoefficient
    {k : Type*} [Field k]
    (m : ℤ) (a : k) (W D : k⸨X⸩) : k⸨X⸩ :=
  (HahnSeries.single m ((m : k) * a⁻¹) * W ^ 2) / D ^ 3

noncomputable def actualNegativeCorrectionCoefficient
    {k : Type*} [Field k]
    (m : ℤ) (a : k) (W D : k⸨X⸩) : k⸨X⸩ :=
  HahnSeries.truncLT 0 (actualCorrectionCoefficient m a W D)

/-- Exact pole order of the literal manuscript coefficient. -/
theorem actualCorrectionCoefficient_order
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (W D : k⸨X⸩) (hW : W ≠ 0) (hD : D ≠ 0)
    (hWord : W.order = 0) (hDord : D.order = w) :
    (actualCorrectionCoefficient m a W D).order = m - 3 * w := by
  have hmne : (m : k) ≠ 0 := by
    intro h0
    apply hm
    exact (CharP.intCast_eq_zero_iff k 3 m).mp h0
  have hs : HahnSeries.single m ((m : k) * a⁻¹) ≠ (0 : k⸨X⸩) :=
    HahnSeries.single_ne_zero (mul_ne_zero hmne (inv_ne_zero ha))
  have hW2 : W ^ 2 ≠ (0 : k⸨X⸩) := pow_ne_zero 2 hW
  have hnum : HahnSeries.single m ((m : k) * a⁻¹) * W ^ 2 ≠ (0 : k⸨X⸩) :=
    mul_ne_zero hs hW2
  have hD3 : D ^ 3 ≠ (0 : k⸨X⸩) := pow_ne_zero 3 hD
  rw [actualCorrectionCoefficient, order_div _ _ hnum hD3,
    HahnSeries.order_mul hs hW2,
    HahnSeries.order_single (mul_ne_zero hmne (inv_ne_zero ha)),
    HahnSeries.order_pow, hWord, HahnSeries.order_pow, hDord]
  simp

/-- Exact leading coefficient of the literal manuscript coefficient. -/
theorem actualCorrectionCoefficient_leadingCoeff
    {k : Type*} [Field k]
    (m : ℤ) (a W0 D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (W D : k⸨X⸩) (hW : W ≠ 0) (hD : D ≠ 0)
    (hWlead : W.leadingCoeff = W0) (hDlead : D.leadingCoeff = D0) :
    (actualCorrectionCoefficient m a W D).leadingCoeff =
      (m : k) * a⁻¹ * W0 ^ 2 * (D0 ^ 3)⁻¹ := by
  let N : k⸨X⸩ := HahnSeries.single m ((m : k) * a⁻¹) * W ^ 2
  let Q : k⸨X⸩ := actualCorrectionCoefficient m a W D
  have hD3 : D ^ 3 ≠ (0 : k⸨X⸩) := pow_ne_zero 3 hD
  have hQD : Q * D ^ 3 = N := by
    dsimp [Q, N, actualCorrectionCoefficient]
    field_simp [hD]
  have hlead := congrArg HahnSeries.leadingCoeff hQD
  rw [HahnSeries.leadingCoeff_mul Q (D ^ 3)] at hlead
  have hD3lead : (D ^ 3).leadingCoeff = D0 ^ 3 := by
    simp [pow_succ, HahnSeries.leadingCoeff_mul, hDlead]
  have hNlead : N.leadingCoeff = (m : k) * a⁻¹ * W0 ^ 2 := by
    dsimp [N]
    rw [HahnSeries.leadingCoeff_mul,
      HahnSeries.leadingCoeff_of_single]
    simp [pow_succ, HahnSeries.leadingCoeff_mul, hWlead]
  rw [hD3lead, hNlead] at hlead
  apply (mul_right_cancel₀ (pow_ne_zero 3 hD0))
  rw [hlead]
  field_simp [hD0]


/-- At the manuscript pole, truncation preserves the literal coefficient's
leading term. -/
theorem actualNegativeCorrectionCoefficient_coeff_pole
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a W0 D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (W D : k⸨X⸩) (hW : W ≠ 0) (hD : D ≠ 0)
    (hWord : W.order = 0) (hDord : D.order = w)
    (hWlead : W.leadingCoeff = W0) (hDlead : D.leadingCoeff = D0)
    (hpole : m - 3 * w < 0) :
    (actualNegativeCorrectionCoefficient m a W D).coeff (m - 3 * w) =
      (m : k) * a⁻¹ * W0 ^ 2 * (D0 ^ 3)⁻¹ := by
  rw [actualNegativeCorrectionCoefficient, HahnSeries.coeff_truncLT, if_pos hpole]
  have hord := actualCorrectionCoefficient_order
    m w hm a ha W D hW hD hWord hDord
  calc
    (actualCorrectionCoefficient m a W D).coeff (m - 3 * w) =
        (actualCorrectionCoefficient m a W D).leadingCoeff := by
      rw [HahnSeries.leadingCoeff_eq, hord]
    _ = (m : k) * a⁻¹ * W0 ^ 2 * (D0 ^ 3)⁻¹ :=
      actualCorrectionCoefficient_leadingCoeff
        m a W0 D0 ha hD0 W D hW hD hWlead hDlead

/-- No term of the negative truncation occurs below the actual pole. -/
theorem actualNegativeCorrectionCoefficient_coeff_zero_below_pole
    {k : Type*} [Field k] [CharP k 3]
    (m w n : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (W D : k⸨X⸩) (hW : W ≠ 0) (hD : D ≠ 0)
    (hWord : W.order = 0) (hDord : D.order = w)
    (hn : n < m - 3 * w) :
    (actualNegativeCorrectionCoefficient m a W D).coeff n = 0 := by
  rw [actualNegativeCorrectionCoefficient, HahnSeries.coeff_truncLT]
  split_ifs with hneg
  · apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [actualCorrectionCoefficient_order m w hm a ha W D hW hD hWord hDord]
    exact hn
  · rfl

/-- Therefore the negative part has the exact manuscript pole m-3w. -/
theorem actualNegativeCorrectionCoefficient_order
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a W0 D0 : k) (ha : a ≠ 0) (hW0 : W0 ≠ 0) (hD0 : D0 ≠ 0)
    (W D : k⸨X⸩) (hW : W ≠ 0) (hD : D ≠ 0)
    (hWord : W.order = 0) (hDord : D.order = w)
    (hWlead : W.leadingCoeff = W0) (hDlead : D.leadingCoeff = D0)
    (hpole : m - 3 * w < 0) :
    (actualNegativeCorrectionCoefficient m a W D).order = m - 3 * w := by
  let H := actualNegativeCorrectionCoefficient m a W D
  have hcoeff := actualNegativeCorrectionCoefficient_coeff_pole
    m w hm a W0 D0 ha hD0 W D hW hD hWord hDord hWlead hDlead hpole
  have hmne : (m : k) ≠ 0 := by
    intro h0
    apply hm
    exact (CharP.intCast_eq_zero_iff k 3 m).mp h0
  have hcne : (m : k) * a⁻¹ * W0 ^ 2 * (D0 ^ 3)⁻¹ ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hmne (inv_ne_zero ha)) (pow_ne_zero 2 hW0))
      (inv_ne_zero (pow_ne_zero 3 hD0))
  have hHcoeff : H.coeff (m - 3 * w) ≠ 0 := by
    dsimp [H]
    rw [hcoeff]
    exact hcne
  have hle : H.order ≤ m - 3 * w :=
    HahnSeries.order_le_of_coeff_ne_zero hHcoeff
  have hge : m - 3 * w ≤ H.order := by
    by_contra hnot
    have hlt : H.order < m - 3 * w := lt_of_not_ge hnot
    have hz := actualNegativeCorrectionCoefficient_coeff_zero_below_pole
      m w H.order hm a ha W D hW hD hWord hDord hlt
    have hHne : H ≠ 0 := ne_zero_of_coeff_ne_zero hHcoeff
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hHne) hz
  exact le_antisymm hle hge

noncomputable def manuscriptCorrectionH
    {k : Type*} [Field k]
    (m w : ℤ) (R : Nat) (a : k)
    (Wc Dc : Fin (R + 1) → k) : k⸨X⸩ :=
  actualNegativeCorrectionCoefficient m a
    (dilatedFiniteJet R Wc) (shiftedFiniteJet w R Dc)

/-- The finite jets occurring literally in the manuscript have the expected
nonvanishing, order, and leading-coefficient data from W0=1 and D0≠0. -/
theorem manuscriptFiniteJets_data
    {k : Type*} [Field k]
    (w : ℤ) (R : Nat) (D0 : k) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → k)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0) :
    let W := dilatedFiniteJet R Wc
    let D := shiftedFiniteJet w R Dc
    W ≠ 0 ∧ D ≠ 0 ∧ W.order = 0 ∧ D.order = w ∧
      W.leadingCoeff = 1 ∧ D.leadingCoeff = D0 := by
  dsimp
  have hWc0 : Wc ⟨0, Nat.zero_lt_succ R⟩ ≠ 0 := by
    rw [hW0]
    norm_num
  have hDc0ne : Dc ⟨0, Nat.zero_lt_succ R⟩ ≠ 0 := by
    rw [hDc0]
    exact hD0
  have hW : dilatedFiniteJet R Wc ≠ (0 : k⸨X⸩) := by
    apply ne_zero_of_coeff_ne_zero
    rw [dilatedFiniteJet_coeff_zero]
    exact hWc0
  have hF : finiteJet R Dc ≠ (0 : k⸨X⸩) := by
    apply ne_zero_of_coeff_ne_zero
    rw [finiteJet_coeff_zero]
    exact hDc0ne
  have hD : shiftedFiniteJet w R Dc ≠ (0 : k⸨X⸩) := by
    rw [shiftedFiniteJet]
    exact mul_ne_zero (HahnSeries.single_ne_zero (by norm_num)) hF
  refine ⟨hW, hD,
    dilatedFiniteJet_order_zero R Wc hWc0,
    shiftedFiniteJet_order w R Dc hDc0ne, ?_, ?_⟩
  · rw [dilatedFiniteJet_leadingCoeff R Wc hWc0, hW0]
  · rw [shiftedFiniteJet_leadingCoeff w R Dc hDc0ne, hDc0]

/-- For the actual W_i,D_i finite jets, the manuscript H has exact pole
-n_kappa=m-3w and exact leading coefficient m/(a D0^3). -/
theorem manuscriptCorrectionH_order_and_leadingCoeff
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℤ) (R : Nat) (hm : ¬ (3 : ℤ) ∣ m)
    (a D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → k)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0)
    (hpole : m - 3 * w < 0) :
    let H := manuscriptCorrectionH m w R a Wc Dc
    H.order = m - 3 * w ∧
      H.leadingCoeff = (m : k) * a⁻¹ * (D0 ^ 3)⁻¹ := by
  dsimp [manuscriptCorrectionH]
  obtain ⟨hW, hD, hWord, hDord, hWlead, hDlead⟩ :=
    manuscriptFiniteJets_data w R D0 hD0 Wc Dc hW0 hDc0
  have hord := actualNegativeCorrectionCoefficient_order
    m w hm a 1 D0 ha (by norm_num) hD0
    (dilatedFiniteJet R Wc) (shiftedFiniteJet w R Dc)
    hW hD hWord hDord hWlead hDlead hpole
  have hpcoeff := actualNegativeCorrectionCoefficient_coeff_pole
    m w hm a 1 D0 ha hD0
    (dilatedFiniteJet R Wc) (shiftedFiniteJet w R Dc)
    hW hD hWord hDord hWlead hDlead hpole
  refine ⟨hord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hord]
  rw [hpcoeff]
  simp

/-- This is the manuscript's displayed leading-unit exponent, with no
abstract order or leading-coefficient hypotheses left. -/
theorem manuscriptCorrectionExponent_leadingUnit
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℤ) (R : Nat) (hm : ¬ (3 : ℤ) ∣ m)
    (a D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → k)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0)
    (hpole : m - 3 * w < 0) (z : k) :
    correctionExponent (manuscriptCorrectionH m w R a Wc Dc)
        (principalUnit (3 * w - m) z) =
      z / (a * D0 ^ 3) := by
  let H := manuscriptCorrectionH m w R a Wc Dc
  let n : ℤ := 3 * w - m
  obtain ⟨hHord0, hHlead⟩ :=
    manuscriptCorrectionH_order_and_leadingCoeff
      m w R hm a D0 ha hD0 Wc Dc hW0 hDc0 hpole
  have hn : 0 < n := by dsimp [n]; omega
  have hmcast : (m : k) ≠ 0 := by
    intro h0
    apply hm
    exact (CharP.intCast_eq_zero_iff k 3 m).mp h0
  have hncast_eq : (n : k) = -(m : k) := by
    dsimp [n]
    push_cast
    have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
    linear_combination w * h3
  have hncast : (n : k) ≠ 0 := by
    rw [hncast_eq]
    exact neg_ne_zero.mpr hmcast
  have hHord : H.order = -n := by
    dsimp [H, n]
    rw [hHord0]
    ring
  by_cases hz : z = 0
  · subst z
    have hder1 : LaurentSeries.derivative k (1 : k⸨X⸩) = 0 := by
      simpa using GL3LLC.LaurentSupport.derivative_natCast_zero (k := k) 1
    have hlog1 : logDerivative (1 : k⸨X⸩) = 0 := by
      rw [logDerivative, hder1]
      simp
    simp [principalUnit, correctionExponent, hlog1]
    rfl
  · have hgen := correctionExponent_principalUnit H n z
      ((m : k) * a⁻¹ * (D0 ^ 3)⁻¹) hn hz hncast hHord hHlead
    change correctionExponent H (principalUnit n z) = _
    rw [hgen, hncast_eq]
    have hm2 : (m : k) ^ 2 = 1 :=
      GL3LLC.LaurentSupport.intCast_sq_eq_one_of_not_three_dvd m hm
    field_simp [ha, hD0]
    rw [hm2]

/-- The literal correction value has exact formal depth n_kappa=3w-m. -/
theorem manuscriptCorrectionValue_exact_depth
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ) (hPsi : Psi ≠ 1)
    (m w : ℤ) (R : Nat) (hm : ¬ (3 : ℤ) ∣ m)
    (a D0 : k) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → k)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0)
    (hpole : m - 3 * w < 0) :
    let H := manuscriptCorrectionH m w R a Wc Dc
    (∃ z : k,
      correctionValue Psi H (principalUnit (3 * w - m) z) ≠ 1) ∧
    (∀ t : k⸨X⸩, 3 * w - m < t.order →
      correctionValue Psi H (1 + t) = 1) := by
  dsimp
  let H := manuscriptCorrectionH m w R a Wc Dc
  let n : ℤ := 3 * w - m
  obtain ⟨hHord0, hHlead⟩ :=
    manuscriptCorrectionH_order_and_leadingCoeff
      m w R hm a D0 ha hD0 Wc Dc hW0 hDc0 hpole
  have hn : 0 ≤ n := by dsimp [n]; omega
  have hHord : H.order = -n := by
    dsimp [H, n]
    rw [hHord0]
    ring
  have hH : H ≠ 0 := by
    intro h0
    have hc := congrArg HahnSeries.leadingCoeff h0
    rw [hHlead] at hc
    have hmcast : (m : k) ≠ 0 := by
      intro hm0
      apply hm
      exact (CharP.intCast_eq_zero_iff k 3 m).mp hm0
    have hleadne : (m : k) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
        (inv_ne_zero (pow_ne_zero 3 hD0))
    exact hleadne (by simpa using hc)
  constructor
  · obtain ⟨x, hx⟩ := exists_addChar_ne_one Psi hPsi
    let c : k := a * D0 ^ 3
    let z : k := x * c
    refine ⟨z, ?_⟩
    rw [correctionValue,
      manuscriptCorrectionExponent_leadingUnit
        m w R hm a D0 ha hD0 Wc Dc hW0 hDc0 hpole z]
    have hzdiv : z / (a * D0 ^ 3) = x := by
      dsimp [z, c]
      field_simp [ha, hD0]
    rw [hzdiv]
    exact hx
  · intro t ht
    change correctionValue Psi H (1 + t) = 1
    apply correctionValue_one_add_eq_one_of_order_gt Psi H t n hn hH hHord
    exact ht

/-- When the chosen cube root satisfies `A^3=W`, the generic residue
coefficient used in the formal residue lemma is exactly the literal
coefficient `m W(U^3)^2/(a U^{-m} D(U)^3)` of the manuscript. -/
theorem residueCoefficient_eq_actual_of_cube
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (a : k) (ha : a ≠ 0)
    (A W D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) :
    residueCoefficient m a A D =
      actualCorrectionCoefficient m a W D := by
  rw [residueCoefficient_eq_shifted_cube m a ha A D hD]
  rw [actualCorrectionCoefficient, ← hAW]
  field_simp [hD]

/-- The same identification holds after taking the negative part `H`. -/
theorem negativeResidueCoefficient_eq_actual_of_cube
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (a : k) (ha : a ≠ 0)
    (A W D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) :
    negativeResidueCoefficient m a A D =
      actualNegativeCorrectionCoefficient m a W D := by
  rw [negativeResidueCoefficient, actualNegativeCorrectionCoefficient,
    residueCoefficient_eq_actual_of_cube m a ha A W D hD hAW]

/-- Literal finite-jet form of manuscript Lemma `lem:formal-cubic-residue`.
Here `W=A^3`, exactly as in the stationary-correction proof. -/
theorem formal_cubic_residue_actual
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) :
    (logResidue
      (C ^ 2 * A ^ 2 /
        ((2 : k⸨X⸩) * phase m a C * D))) ^ 3 =
      logResidue
        (actualNegativeCorrectionCoefficient m a W D *
          logDerivative (phase m a C)) := by
  rw [← negativeResidueCoefficient_eq_actual_of_cube
    m a ha A W D hD hAW]
  exact formal_cubic_residue m hm a ha A C D hD

theorem correctionExponent_single_zero_of_coeff_zero
    {k : Type*} [Field k]
    (H : k⸨X⸩) (r : ℤ) (c : k) (hc : c ≠ 0)
    (hH0 : H.coeff 0 = 0) :
    correctionExponent H (HahnSeries.single r c) = 0 := by
  rw [correctionExponent, logDerivative_single r c hc]
  change -(H * HahnSeries.single 0 (r : k)).coeff 0 = 0
  rw [HahnSeries.coeff_mul_single_zero, hH0, zero_mul, neg_zero]

theorem actualNegativeCorrectionCoefficient_coeff_zero
    {k : Type*} [Field k]
    (m : ℤ) (a : k) (W D : k⸨X⸩) :
    (actualNegativeCorrectionCoefficient m a W D).coeff 0 = 0 := by
  simp [actualNegativeCorrectionCoefficient, HahnSeries.coeff_truncLT]

theorem correctionExponent_actual_phase_eq_monomial_unit
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (W C D : k⸨X⸩) :
    correctionExponent (actualNegativeCorrectionCoefficient m a W D)
        (phase m a C) =
      correctionExponent (actualNegativeCorrectionCoefficient m a W D)
        (1 + C ^ 3 / monomial m a) := by
  let H := actualNegativeCorrectionCoefficient m a W D
  let v := 1 + C ^ 3 / monomial m a
  have hu : monomial m a ≠ (0 : k⸨X⸩) := by
    simp [monomial, ha]
  have hx : phase m a C ≠ (0 : k⸨X⸩) :=
    phase_ne_zero m hm a ha C
  have hfac : phase m a C = monomial m a * v := by
    dsimp [v, phase]
    field_simp [hu]
  have hv : v ≠ (0 : k⸨X⸩) := by
    intro hv0
    apply hx
    rw [hfac, hv0, mul_zero]
  rw [hfac, correctionExponent_mul H (monomial m a) v hu hv]
  have hmono : correctionExponent H (monomial m a) = 0 := by
    apply correctionExponent_single_zero_of_coeff_zero
    · exact ha
    · dsimp [H]
      exact actualNegativeCorrectionCoefficient_coeff_zero m a W D
  rw [hmono, zero_add]

theorem correctionExponent_actual_phase_eq_cube_unit
    {k : Type*} [Field k] [CharP k 3]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (W C D : k⸨X⸩) (hC : C ≠ 0) :
    correctionExponent (actualNegativeCorrectionCoefficient m a W D)
        (phase m a C) =
      correctionExponent (actualNegativeCorrectionCoefficient m a W D)
        (1 + monomial m a / C ^ 3) := by
  let H := actualNegativeCorrectionCoefficient m a W D
  let v := 1 + monomial m a / C ^ 3
  have hC3 : C ^ 3 ≠ (0 : k⸨X⸩) := pow_ne_zero 3 hC
  have hx : phase m a C ≠ (0 : k⸨X⸩) :=
    phase_ne_zero m hm a ha C
  have hfac : phase m a C = C ^ 3 * v := by
    dsimp [v, phase]
    field_simp [hC3]
    ring
  have hv : v ≠ (0 : k⸨X⸩) := by
    intro hv0
    apply hx
    rw [hfac, hv0, mul_zero]
  rw [hfac, correctionExponent_mul H (C ^ 3) v hC3 hv,
    correctionExponent_cube_zero H C, zero_add]

theorem correctionValue_one
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) :
    correctionValue Psi H 1 = 1 := by
  rw [correctionValue, correctionExponent, logDerivative]
  have hder : LaurentSeries.derivative k (1 : k⸨X⸩) = 0 := by
    simpa using GL3LLC.LaurentSupport.derivative_natCast_zero (k := k) 1
  rw [hder]
  simp [logResidue]

noncomputable def formalCorrectionCharacter
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) :
    (k⸨X⸩)ˣ →* ℂˣ where
  toFun y := correctionValue Psi H (y : k⸨X⸩)
  map_one' := correctionValue_one Psi H
  map_mul' y z := by
    simpa using correctionValue_mul Psi H
      (y : k⸨X⸩) (z : k⸨X⸩) (Units.ne_zero y) (Units.ne_zero z)

@[simp] theorem formalCorrectionCharacter_apply
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) (y : (k⸨X⸩)ˣ) :
    formalCorrectionCharacter Psi H y =
      correctionValue Psi H (y : k⸨X⸩) := rfl

/-- Formal core of the stationary-correction evaluation in
Lemma `lem:normalized-cubic-stationary`.  The only extra input here is the
Frobenius invariance of the residue-field additive character, a classical
property of the character defined through the absolute trace. -/
theorem stationaryCorrection_residue_bridge
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ)
    (hFrob : ∀ z : k, Psi (z ^ 3) = Psi z)
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) :
    correctionValue Psi (actualNegativeCorrectionCoefficient m a W D)
        (phase m a C) =
      Psi (-
        logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : k⸨X⸩) * phase m a C * D))) := by
  let Z : k :=
    logResidue
      (C ^ 2 * A ^ 2 /
        ((2 : k⸨X⸩) * phase m a C * D))
  have hres := formal_cubic_residue_actual
    m hm a ha A W C D hD hAW
  change correctionValue Psi (actualNegativeCorrectionCoefficient m a W D)
      (phase m a C) = Psi (-Z)
  rw [correctionValue, correctionExponent]
  have hcube : (-Z) ^ 3 = -(Z ^ 3) := by ring
  rw [show logResidue
      (actualNegativeCorrectionCoefficient m a W D *
        logDerivative (phase m a C)) = Z ^ 3 by
      simpa [Z] using hres.symm]
  rw [← hcube, hFrob]

/-- The branch (3d<m): after the stationary residue is evaluated, factoring
the phase by the beta monomial leaves exactly the principal unit (1+C^3/beta)
used in the manuscript definition of (v_c). -/
theorem stationaryCorrection_monomial_unit
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ)
    (hFrob : ∀ z : k, Psi (z ^ 3) = Psi z)
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) :
    correctionValue Psi (actualNegativeCorrectionCoefficient m a W D)
        (1 + C ^ 3 / monomial m a) =
      Psi (-
        logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : k⸨X⸩) * phase m a C * D))) := by
  rw [← stationaryCorrection_residue_bridge Psi hFrob
    m hm a ha A W C D hD hAW]
  rw [correctionValue, correctionValue,
    correctionExponent_actual_phase_eq_monomial_unit
      m hm a ha W C D]

/-- The branch (3d>m): factoring the phase by the cube (C^3) leaves
exactly the principal unit (1+beta/C^3); the cube has zero logarithmic
differential in characteristic three. -/
theorem stationaryCorrection_cube_unit
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ)
    (hFrob : ∀ z : k, Psi (z ^ 3) = Psi z)
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) (hC : C ≠ 0) :
    correctionValue Psi (actualNegativeCorrectionCoefficient m a W D)
        (1 + monomial m a / C ^ 3) =
      Psi (-
        logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : k⸨X⸩) * phase m a C * D))) := by
  rw [← stationaryCorrection_residue_bridge Psi hFrob
    m hm a ha A W C D hD hAW]
  rw [correctionValue, correctionValue,
    correctionExponent_actual_phase_eq_cube_unit
      m hm a ha W C D hC]

end GL3LLC.CorrectionCharacter
