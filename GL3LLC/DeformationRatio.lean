import GL3LLC.LaurentWittLift
import GL3LLC.WittCritical

/-!
# Expansion of the deformed base parameter

The shift of the Laurent coefficient in degree `1-m` leaves the leading
unit unchanged. The next coefficient of the new base parameter detects
the nonconstant polynomial defining its separable locus.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open HahnSeries

noncomputable section

variable {k K : Type} [Field k] [Field K]

section Laurent

variable {R S : Type} [CommRing R] [CommRing S]

private theorem order_eq_at {x : R⸨X⸩} {i : ℤ} (hi : x.coeff i ≠ 0)
    (h : ∀ j : ℤ, j < i → x.coeff j = 0) : x.order = i := by
  refine le_antisymm (order_le_of_coeff_ne_zero hi) ?_
  by_contra! he
  exact hi (by rw [coeff_order_eq_zero.mp (h _ he), coeff_zero])

private theorem isUnit_of_leading (x : R⸨X⸩) (hx : IsUnit (x.coeff x.order)) :
    IsUnit x := by
  have hp : IsUnit x.powerSeriesPart := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
    exact hx
  have hm : IsUnit (single x.order (1 : R)) := by
    apply isUnit_iff_exists_inv.mpr
    exact ⟨single (-x.order) 1, by simp⟩
  simpa only [LaurentSeries.single_order_mul_powerSeriesPart] using
    hm.mul (hp.map (ofPowerSeries ℤ R))

private theorem coeff_next_mul (x y : R⸨X⸩) :
    (x*y).coeff (x.order + y.order + 1) =
    x.coeff (x.order + 1) * y.coeff y.order + y.coeff (y.order + 1) * x.coeff x.order := by
  have he : x * y = single (x.order + y.order) 1 *
      ((x.powerSeriesPart * y.powerSeriesPart : R⟦X⟧) : R⸨X⸩) := by
    rw [map_mul,
      show single (x.order + y.order) (1 : R) = single x.order 1 * single y.order 1 by simp,
      mul_mul_mul_comm, LaurentSeries.single_order_mul_powerSeriesPart,
      LaurentSeries.single_order_mul_powerSeriesPart]
  rw [he, coeff_single_mul, add_sub_cancel_left, one_mul,
    show (1 : ℤ) = ↑(1 : ℕ) by rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_one_mul]
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]

private theorem map_single (f : R →+* S) (j : ℤ) (x : R) :
    WittLift.map f (single j x) = single j (f x) := by
  ext i
  rw [WittLift.map_coeff, coeff_single, coeff_single]
  split <;> simp

private theorem map_order_of_leading (f : R →+* S) (x : R⸨X⸩)
    (h : f (x.coeff x.order) ≠ 0) : (WittLift.map f x).order = x.order := by
  apply order_eq_at (by rw [WittLift.map_coeff]; exact h)
  intro i hi
  rw [WittLift.map_coeff, coeff_eq_zero_of_lt_order hi, map_zero]

end Laurent

variable (β : k⸨X⸩) (m w : ℕ) (d : k) (c g : kˣ)

/-- The deformed Laurent series in the denominator. -/
def familyBeta : k[X]⸨X⸩ :=
  WittLift.map Polynomial.C β -
    single (1 - (m : ℤ)) (Polynomial.C d * Polynomial.X ^ w)

/-- The base parameter over the full polynomial coefficient ring. -/
def familyT : k[X]⸨X⸩ :=
  single (3 - (m : ℤ)) (Polynomial.C (c : k)) * Ring.inverse (familyBeta β m w d)

/-- Relative first correction to the leading coefficient of the parameter. -/
def familyL : k[X] :=
  Polynomial.C (β.coeff (1 - (m : ℤ)) / (g : k)) -
    Polynomial.C (d / (g : k)) * Polynomial.X ^ w

theorem familyBeta_coeff_next :
    (familyBeta β m w d).coeff (1 - (m : ℤ)) =
      Polynomial.C (β.coeff (1 - (m : ℤ))) - Polynomial.C d * Polynomial.X ^ w := by
  rw [familyBeta, coeff_sub, WittLift.map_coeff, coeff_single_same]

variable (hβ : β.order = -(m : ℤ)) (hg : β.coeff (-(m : ℤ)) = -(g : k))

include hg in
theorem familyBeta_coeff_leading :
    (familyBeta β m w d).coeff (-(m : ℤ)) = Polynomial.C (-(g : k)) := by
  rw [familyBeta, coeff_sub, WittLift.map_coeff, hg, coeff_single, if_neg (by omega), sub_zero]

section Leading

include hβ hg

theorem familyBeta_order : (familyBeta β m w d).order = -(m : ℤ) := by
  apply order_eq_at
  · rw [familyBeta_coeff_leading β m w d g hg, Polynomial.C_ne_zero]
    exact neg_ne_zero.mpr g.ne_zero
  intro i hi
  rw [familyBeta, coeff_sub, WittLift.map_coeff, coeff_eq_zero_of_lt_order (hi.trans_eq hβ.symm),
    map_zero, coeff_single, if_neg (by omega), sub_zero]

theorem familyBeta_isUnit : IsUnit (familyBeta β m w d) := by
  apply isUnit_of_leading
  rw [familyBeta_order β m w d g hβ hg, familyBeta_coeff_leading β m w d g hg]
  exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr g.ne_zero)).map Polynomial.C

theorem familyT_mul :
    familyT β m w d c * familyBeta β m w d =
      single (3 - (m : ℤ)) (Polynomial.C (c : k)) :=
  Ring.inverse_mul_cancel_right _ _ (familyBeta_isUnit β m w d g hβ hg)

theorem familyT_ne_zero : familyT β m w d c ≠ 0 := by
  intro he
  have h := familyT_mul β m w d c g hβ hg
  rw [he, zero_mul] at h
  exact single_ne_zero (Polynomial.C_ne_zero.mpr c.ne_zero) h.symm

theorem familyT_order : (familyT β m w d c).order = 3 := by
  have he := congrArg HahnSeries.order (familyT_mul β m w d c g hβ hg)
  rw [order_mul (familyT_ne_zero β m w d c g hβ hg)
      (familyBeta_isUnit β m w d g hβ hg).ne_zero,
    familyBeta_order β m w d g hβ hg, order_single (Polynomial.C_ne_zero.mpr c.ne_zero)] at he
  omega

theorem familyT_coeff_three :
    (familyT β m w d c).coeff 3 = Polynomial.C (-(c : k) / (g : k)) := by
  have h := coeff_mul_order_add_order (familyT β m w d c) (familyBeta β m w d)
  rw [leadingCoeff_eq, leadingCoeff_eq, familyT_mul β m w d c g hβ hg,
    familyT_order β m w d c g hβ hg, familyBeta_order β m w d g hβ hg,
    familyBeta_coeff_leading β m w d g hg, ← sub_eq_add_neg, coeff_single_same] at h
  apply mul_right_cancel₀ (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr g.ne_zero))
  rw [← h, ← map_mul, mul_neg, div_mul_cancel₀ _ g.ne_zero, neg_neg]

omit hβ hg in
theorem familyL_mul :
    familyL β m w d g * Polynomial.C (g : k) = (familyBeta β m w d).coeff (1 - (m : ℤ)) := by
  rw [familyBeta_coeff_next, familyL, sub_mul, ← map_mul, div_mul_cancel₀ _ g.ne_zero,
    mul_right_comm, ← map_mul, div_mul_cancel₀ _ g.ne_zero]

theorem familyT_coeff_four :
    (familyT β m w d c).coeff 4 = (familyT β m w d c).coeff 3 * familyL β m w d g := by
  have h := coeff_next_mul (familyT β m w d c) (familyBeta β m w d)
  rw [familyT_mul β m w d c g hβ hg, familyT_order β m w d c g hβ hg,
    familyBeta_order β m w d g hβ hg, familyBeta_coeff_leading β m w d g hg,
    coeff_single, if_neg (by omega), show (3 : ℤ) + 1 = 4 by decide,
    show -(m : ℤ) + 1 = 1 - (m : ℤ) by omega, map_neg, ← familyL_mul β m w d g] at h
  apply mul_right_cancel₀ (Polynomial.C_ne_zero.mpr g.ne_zero)
  linear_combination h

/-- The normalized coefficient is a polynomial. Its denominator is a
nonzero constant, so the ring inverse is defined before specialization. -/
theorem familyT_ratio :
    (familyT β m w d c).coeff 4 * Ring.inverse ((familyT β m w d c).coeff 3) =
      familyL β m w d g := by
  have hu : IsUnit ((familyT β m w d c).coeff 3) := by
    rw [familyT_coeff_three β m w d c g hβ hg]
    exact (isUnit_iff_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr c.ne_zero) g.ne_zero)).map
      Polynomial.C
  rw [familyT_coeff_four β m w d c g hβ hg, mul_comm _ (familyL β m w d g),
    Ring.mul_inverse_cancel_right _ _ hu]

end Leading

section Open

variable (hw : 0 < w) (hd : d ≠ 0)

include hw hd

theorem familyL_degree : (familyL β m w d g).natDegree = w := by
  have h := Polynomial.natDegree_C_mul_X_pow w _ (div_ne_zero hd g.ne_zero)
  rw [familyL, Polynomial.natDegree_sub_eq_right_of_natDegree_lt
    (by rw [Polynomial.natDegree_C, h]; exact hw), h]

theorem familyL_ne_constant (z : k) : familyL β m w d g ≠ Polynomial.C z := by
  intro he
  have h := familyL_degree β m w d g hw hd
  rw [he, Polynomial.natDegree_C] at h
  omega

theorem familyL_ne_zero : familyL β m w d g ≠ 0 := by
  simpa only [map_zero] using familyL_ne_constant β m w d g hw hd 0

/-- The principal open is nonempty even on the original finite field. -/
theorem familyL_open :
    ∃ z : k, (z = 0 ∨ z = 1) ∧ (familyL β m w d g).eval z ≠ 0 := by
  by_cases hx : (familyL β m w d g).eval 0 = 0
  · refine ⟨1, Or.inr rfl, ?_⟩
    simp only [familyL, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow hw.ne', mul_zero, sub_zero] at hx
    simpa only [familyL, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, hx, zero_sub, neg_ne_zero]
      using div_ne_zero hd g.ne_zero
  exact ⟨0, Or.inl rfl, hx⟩

end Open

/-- Specializing the parameter acts coefficientwise on the deformation. -/
theorem familyBeta_specialize (f : k[X] →+* K) :
    WittLift.map f (familyBeta β m w d) =
      WittLift.map (f.comp Polynomial.C) β -
        single (1 - (m : ℤ)) (f (Polynomial.C d) * f Polynomial.X ^ w) := by
  rw [familyBeta, map_sub, map_single, map_mul, map_pow]
  congr 1

theorem familyBeta_zero (hw : 0 < w) :
    WittLift.map (Polynomial.evalRingHom 0) (familyBeta β m w d) = β := by
  rw [familyBeta_specialize, show Polynomial.evalRingHom (0 : k) Polynomial.X = 0 from
    Polynomial.eval_X, zero_pow hw.ne', mul_zero,
    show single (1 - (m : ℤ)) (0 : k) = 0 by simp, sub_zero]
  ext i
  rw [WittLift.map_coeff, RingHom.comp_apply]
  exact Polynomial.eval_C

private theorem map_C_ne_zero (f : k[X] →+* K) {z : k} (hz : z ≠ 0) :
    f (Polynomial.C z) ≠ 0 := by
  change (f.comp Polynomial.C) z ≠ 0
  rw [← map_zero (f.comp Polynomial.C)]
  exact (f.comp Polynomial.C).injective.ne hz

section Specialization

include hβ hg

omit hβ in
theorem familyBeta_specialize_coeff (f : k[X] →+* K) :
    (WittLift.map f (familyBeta β m w d)).coeff (-(m : ℤ)) = f (Polynomial.C (-(g : k))) := by
  rw [WittLift.map_coeff, familyBeta_coeff_leading β m w d g hg]

theorem familyBeta_specialize_order (f : k[X] →+* K) :
    (WittLift.map f (familyBeta β m w d)).order = -(m : ℤ) := by
  rw [map_order_of_leading, familyBeta_order β m w d g hβ hg]
  rw [familyBeta_order β m w d g hβ hg, familyBeta_coeff_leading β m w d g hg]
  exact map_C_ne_zero f (neg_ne_zero.mpr g.ne_zero)

theorem familyBeta_specialize_ord [Finite K] (f : k[X] →+* K) :
    ord K⸨X⸩ (WittLift.map f (familyBeta β m w d)) = ↑(-(m : ℤ)) := by
  rw [ord_laurent ((familyBeta_isUnit β m w d g hβ hg).map (WittLift.map f)).ne_zero,
    familyBeta_specialize_order β m w d g hβ hg]

theorem familyT_specialize (f : k[X] →+* K) :
    (WittLift.map f (familyT β m w d c)).order = 3 ∧
    WittLift.map f (familyT β m w d c) * WittLift.map f (familyBeta β m w d) =
      single (3 - (m : ℤ)) (f (Polynomial.C (c : k))) := by
  constructor
  · rw [map_order_of_leading, familyT_order β m w d c g hβ hg]
    rw [familyT_order β m w d c g hβ hg, familyT_coeff_three β m w d c g hβ hg]
    exact map_C_ne_zero f (div_ne_zero (neg_ne_zero.mpr c.ne_zero) g.ne_zero)
  rw [← map_mul, familyT_mul β m w d c g hβ hg, map_single]

theorem familyT_specialize_ratio (f : k[X] →+* K) :
    (WittLift.map f (familyT β m w d c)).coeff 4 /
      (WittLift.map f (familyT β m w d c)).coeff 3 = f (familyL β m w d g) := by
  rw [WittLift.map_coeff, WittLift.map_coeff, familyT_coeff_four β m w d c g hβ hg,
    familyT_coeff_three β m w d c g hβ hg, map_mul, mul_div_cancel_left₀ _
      (map_C_ne_zero f (div_ne_zero (neg_ne_zero.mpr c.ne_zero) g.ne_zero))]

theorem familyT_specialize_ord [Finite K] (f : k[X] →+* K) :
    ord K⸨X⸩ (WittLift.map f (familyT β m w d c)) = 3 := by
  have he := (familyT_specialize β m w d c g hβ hg f).1
  have hx : WittLift.map f (familyT β m w d c) ≠ 0 := by
    intro hx
    rw [hx, order_zero] at he
    omega
  rw [ord_laurent hx, he]
  rfl

theorem familyT_zero (hw : 0 < w) :
    WittLift.map (Polynomial.evalRingHom 0) (familyT β m w d c) = criticalB m c / β := by
  have h := (familyT_specialize β m w d c g hβ hg (Polynomial.evalRingHom 0)).2
  rw [familyBeta_zero β m w d hw, show Polynomial.evalRingHom (0 : k) (Polynomial.C (c : k)) =
    (c : k) from Polynomial.eval_C] at h
  have hn : β ≠ 0 := by
    intro hz
    rw [hz, coeff_zero] at hg
    exact (neg_ne_zero.mpr g.ne_zero) hg.symm
  exact (eq_div_iff hn).mpr h

variable [CharP K 3]

/-- On the principal open `L ≠ 0` the derivative has order three.
The degree-three coefficient contributes zero in characteristic three. -/
theorem familyT_derivative (f : k[X] →+* K) (hf : f (familyL β m w d g) ≠ 0) :
    (LaurentSeries.derivative K (WittLift.map f (familyT β m w d c))).order = 3 ∧
    LaurentSeries.derivative K (WittLift.map f (familyT β m w d c)) ≠ 0 := by
  let t := WittLift.map f (familyT β m w d c)
  have ht : t.order = 3 := (familyT_specialize β m w d c g hβ hg f).1
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hc : (LaurentSeries.derivative K t).coeff 3 ≠ 0 := by
    rw [LaurentSupport.derivative_coeff, Int.cast_ofNat, h3, zero_add, one_mul,
      show (3 : ℤ) + 1 = 4 by decide]
    unfold t
    rw [WittLift.map_coeff, familyT_coeff_four β m w d c g hβ hg,
      familyT_coeff_three β m w d c g hβ hg, map_mul]
    exact mul_ne_zero (map_C_ne_zero f (div_ne_zero (neg_ne_zero.mpr c.ne_zero) g.ne_zero)) hf
  refine ⟨order_eq_at hc ?_, ?_⟩
  · intro i hi
    rw [LaurentSupport.derivative_coeff]
    by_cases h : i + 1 = 3
    · rw [← Int.cast_one, ← Int.cast_add, h, Int.cast_ofNat, h3, zero_mul]
    rw [coeff_eq_zero_of_lt_order (show i + 1 < t.order by omega), mul_zero]
  · intro hz
    exact hc (by rw [show LaurentSeries.derivative K t = 0 from hz, coeff_zero])

theorem familyT_derivative_ord [Finite K] (f : k[X] →+* K) (hf : f (familyL β m w d g) ≠ 0) :
    ord K⸨X⸩ (LaurentSeries.derivative K (WittLift.map f (familyT β m w d c))) = 3 := by
  obtain ⟨ho, hn⟩ := familyT_derivative β m w d c g hβ hg f hf
  rw [ord_laurent hn, ho]
  rfl

end Specialization

end

end GL3LLC.WittPolar
