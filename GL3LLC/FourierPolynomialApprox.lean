import GL3LLC.LaurentChainRule
import GL3LLC.LaurentResidueCharacter
import GL3LLC.IwahoriTopology
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Polynomial coordinates for separable Laurent parameters

Truncate beyond twice the derivative order and append a monomial of
degree prime to the characteristic. The Newton corrections for this
polynomial stay in a compact ball about the original uniformizer.
Intersecting the closed sets of approximate solutions produces an
exact parameter, and the derivation chain rule compares differentials.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields

namespace GL3LLC.Fourier

open LaurentEmbedding
noncomputable section

section Lift

variable {k : Type} [Field k] [Finite k]
local notation "E" => k⸨X⸩

private def coeffMap (k : Type) [Field k] [Finite k] : k →+* ringOfIntegers k⸨X⸩ :=
  (algebraMap k k⸨X⸩).codRestrict _ (fun c => by
    rw [← mem_lattice_zero_iff, laurent_mem_lattice_iff, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply]
    exact fun _ h => HahnSeries.coeff_single_of_ne h.ne)

private theorem eval_coe (P : k[X]) (x : ringOfIntegers E) :
    ((P.map (coeffMap k)).eval x).val = Polynomial.aeval (x : E) P := by
  rw [Polynomial.eval_map, Polynomial.aeval_def]
  exact Polynomial.hom_eval₂ P (coeffMap k) (ringOfIntegers E).subtype x

private theorem integral_aeval (P : k[X]) (x : E) (hx : x ∈ lattice E 0) :
    Polynomial.aeval x P ∈ lattice E 0 := by
  let x₀ : ringOfIntegers E := ⟨x, (mem_lattice_zero_iff E).mp hx⟩
  change Polynomial.aeval (x₀ : E) P ∈ _
  rw [← eval_coe, mem_lattice_zero_iff]
  exact Subtype.property _

private theorem eval_taylor (P : k[X]) (x y : E) (hx : x ∈ lattice E 0)
    (hy : y ∈ lattice E 0) :
    ∃ c ∈ lattice E 0, Polynomial.aeval (x + y) P =
      c * y ^ 2 + Polynomial.aeval x (Polynomial.derivative P) * y + Polynomial.aeval x P := by
  let x₀ : ringOfIntegers E := ⟨x, (mem_lattice_zero_iff E).mp hx⟩
  let y₀ : ringOfIntegers E := ⟨y, (mem_lattice_zero_iff E).mp hy⟩
  obtain ⟨c, he⟩ := (P.map (coeffMap k)).exists_mul_sq_add_linear_part_eq_eval_add x₀ y₀
  refine ⟨c, (mem_lattice_zero_iff E).mpr c.property, ?_⟩
  rw [Polynomial.derivative_map] at he
  have hh := congrArg Subtype.val he.symm
  rw [Subring.coe_add, Subring.coe_add, Subring.coe_mul, Subring.coe_mul, Subring.coe_pow,
    eval_coe, eval_coe, eval_coe, Subring.coe_add] at hh
  exact hh

private theorem eval_congr (P : k[X]) (x y : E) (r : ℤ) (hr : 0 ≤ r)
    (hx : x ∈ lattice E 0) (hy : y ∈ lattice E r) :
    Polynomial.aeval (x + y) P - Polynomial.aeval x P ∈ lattice E r := by
  obtain ⟨c, hc, he⟩ := eval_taylor P x y hx (lattice_antitone E hr hy)
  rw [he, add_sub_cancel_right, pow_two]
  apply add_mem_lattice
  · exact lattice_antitone E (by omega : r ≤ 0 + (r + r))
      (mul_mem_lattice E hc (mul_mem_lattice E hy hy))
  simpa only [zero_add] using mul_mem_lattice E (integral_aeval (Polynomial.derivative P) x hx) hy

private theorem ord_congr {x y : E} {d r : ℤ}
    (hx : ord E x = (d : WithTop ℤ)) (hy : y - x ∈ lattice E r) (h : d < r) :
    ord E y = (d : WithTop ℤ) := by
  have hl : ord E x < ord E (y - x) := hx ▸
    (WithTop.coe_lt_coe.mpr h).trans_le ((mem_lattice E).mp hy)
  have he := ord_add_eq_min E hl.ne'
  rwa [sub_add_cancel, min_eq_right hl.le, hx] at he

variable (P : k[X]) (t x : k⸨X⸩) (d : ℤ)
  (hd : 0 ≤ d) (hx : x ∈ lattice k⸨X⸩ 0)
  (hD : ord k⸨X⸩ (Polynomial.aeval x (Polynomial.derivative P)) = (d : WithTop ℤ))
  (herr : t - Polynomial.aeval x P ∈ lattice k⸨X⸩ (2 * d + 2))

include hd hx hD herr in
private theorem newton (n : ℕ) :
    ∃ z : E, z ∈ lattice E (d + 2) ∧ t - Polynomial.aeval (x + z) P ∈ lattice E (2 * d + 2 + n) := by
  induction n with
  | zero => exact ⟨0, zero_mem _, by simpa only [add_zero, Nat.cast_zero] using herr⟩
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := ih
    let y := x + z
    have hy : y ∈ lattice E 0 := add_mem_lattice E hx (lattice_antitone E (by omega) hz)
    let p := Polynomial.aeval y (Polynomial.derivative P)
    have hp : ord E p = (d : WithTop ℤ) :=
      ord_congr hD (eval_congr (Polynomial.derivative P) x z (d + 2) (by omega) hx hz) (by omega)
    have hp0 : p ≠ 0 := (ord_ne_top_iff E).mp (by simp [hp])
    let h := (t - Polynomial.aeval y P) / p
    have hh : h ∈ lattice E (d + 2 + n) := by
      unfold h
      rw [div_mem_lattice_iff E _ _ _ _ hp,
        show d + (d + 2 + n) = 2 * d + 2 + n by omega]
      exact he
    obtain ⟨c, hc, hpoly⟩ := eval_taylor P y h hy (lattice_antitone E (by omega) hh)
    refine ⟨z + h, add_mem_lattice E hz (lattice_antitone E (by omega) hh), ?_⟩
    have hph : p * h = t - Polynomial.aeval y P := mul_div_cancel₀ _ hp0
    rw [← add_assoc]
    change t - Polynomial.aeval (y + h) P ∈ _
    rw [hpoly]
    change t - (c * h ^ 2 + p * h + _) ∈ _
    rw [hph, show t - (c * h ^ 2 + (t - Polynomial.aeval y P) + Polynomial.aeval y P) =
      -(c * (h * h)) by ring]
    exact neg_mem (lattice_antitone E (by omega : 2 * d + 2 + ↑(n + 1 : ℕ) ≤
      0 + ((d + 2 + n) + (d + 2 + n))) (mul_mem_lattice E hc (mul_mem_lattice E hh hh)))

include hd hx hD herr in
/-- Compactness turns the successive Newton estimates into a single exact root. -/
private theorem hensel :
    ∃ v : E, v - x ∈ lattice E (d + 2) ∧ Polynomial.aeval v P = t := by
  let B : ℕ → Set E := fun n =>
    {z : E | t - Polynomial.aeval (x + z) P ∈ lattice E (2 * d + 2 + n)}
  have hclosed (n : ℕ) : IsClosed (B n) := by
    have h : Continuous (fun z : E => t - Polynomial.aeval (x + z) P) :=
      continuous_const.sub (P.continuous_aeval.comp (continuous_const.add continuous_id))
    exact (IwahoriTopology.isCompact_lattice E (2 * d + 2 + n)).isClosed.preimage h
  obtain ⟨z, hz, h⟩ := (IwahoriTopology.isCompact_lattice E (d + 2)).inter_iInter_nonempty
    B hclosed (by
      intro s
      obtain ⟨n, hn⟩ := s.finite_toSet.bddAbove
      obtain ⟨z, hz, he⟩ := newton P t x d hd hx hD herr n
      refine ⟨z, hz, Set.mem_iInter₂.mpr ?_⟩
      intro i hi
      have hi' : i ≤ n := hn hi
      exact lattice_antitone E (by omega : 2 * d + 2 + i ≤ 2 * d + 2 + n) he)
  refine ⟨x + z, by rwa [add_sub_cancel_left], ?_⟩
  by_contra hne
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff E).mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hm := (mem_lattice E).mp (show t - Polynomial.aeval (x + z) P ∈
    lattice E (2 * d + 2 + ↑e.toNat) from Set.mem_iInter.mp h e.toNat)
  rw [← he, WithTop.coe_le_coe] at hm
  omega

end Lift

open HahnSeries LaurentSupport

variable {k : Type} [Field k]
local notation "X₀" => (single 1 1 : k⸨X⸩)

private theorem eval_parameter (P : k[X]) :
    Polynomial.aeval X₀ P = ofPowerSeries ℤ k (P : k⟦X⟧) := by
  induction P using Polynomial.induction_on with
  | C a =>
      rw [Polynomial.aeval_C, Polynomial.coe_C, ofPowerSeries_C, LaurentSeries.algebraMap_apply]
  | add p q hp hq => rw [Polynomial.coe_add, map_add, map_add, hp, hq]
  | monomial n a _ =>
      rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C,
        map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X, ofPowerSeries_X,
        Polynomial.aeval_C, LaurentSeries.algebraMap_apply, ofPowerSeries_C]

private theorem eval_coeff (P : k[X]) (n : ℕ) :
    (Polynomial.aeval X₀ P).coeff n = P.coeff n := by
  rw [eval_parameter, ofPowerSeries_apply_coeff, Polynomial.coeff_coe]

private theorem derivative_eval (P : k[X]) (v : k⸨X⸩) :
    LaurentSeries.derivative k (Polynomial.aeval v P) =
      Polynomial.aeval v (Polynomial.derivative P) * LaurentSeries.derivative k v :=
  (WittPolar.derivation k).map_aeval P v

variable [Finite k]

private theorem depth_iff (r : ℤ) (x : k⸨X⸩) : x ∈ lattice k⸨X⸩ r ↔ AtLeast r x := by
  rw [laurent_mem_lattice_iff]
  exact ⟨AtLeast.of_coeff, fun h => h.coeff⟩

private theorem integral_parameter : X₀ ∈ lattice k⸨X⸩ 0 := by
  rw [mem_lattice, laurent_ord_monomial]
  exact WithTop.coe_le_coe.mpr (by omega)

private theorem truncate (p : ℕ) [CharP k p] (T : k⸨X⸩) (hT : 0 < T.order) (M : ℕ) :
    ∃ P : k[X], P.coeff 0 = 0 ∧ ¬ p ∣ P.natDegree ∧
      T - Polynomial.aeval X₀ P ∈ lattice k⸨X⸩ (M + 1) := by
  let Q := PowerSeries.trunc (M + 1) (nonnegativePart T)
  let n := p * (M + 1) + 1
  let P := Q + Polynomial.X ^ n
  have hp := CharP.char_is_prime k p
  have hn : M + 1 < n := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos)
  have hn' : ¬ p ∣ n := by
    rw [show n = p * (M + 1) + 1 by rfl, Nat.dvd_add_right (dvd_mul_right _ _), Nat.dvd_one]
    exact hp.ne_one
  have hdeg : P.natDegree = n := by
    have hQ : Q.natDegree < M + 1 := PowerSeries.natDegree_trunc_lt _ _
    unfold P
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow]
    exact hQ.trans hn
  have hcoeff (j : ℕ) (hj : j < M + 1) : P.coeff j = T.coeff j := by
    unfold P Q
    rw [Polynomial.coeff_add, PowerSeries.coeff_trunc, if_pos hj, coeff_nonnegativePart,
      Polynomial.coeff_X_pow, if_neg (hj.trans hn).ne, add_zero]
  refine ⟨P, ?_, hdeg.symm ▸ hn', ?_⟩
  · rw [hcoeff 0 (by omega), Nat.cast_zero]
    exact coeff_eq_zero_of_lt_order hT
  apply (laurent_mem_lattice_iff k _ _).mpr
  intro j hj
  rw [coeff_sub, sub_eq_zero]
  by_cases h : j < 0
  · rw [coeff_eq_zero_of_lt_order (h.trans hT),
      coeff_zero_of_mem_lattice k (integral_aeval P X₀ integral_parameter) h]
  have he := (eval_coeff P j.toNat).trans (hcoeff j.toNat (by omega))
  rw [Int.toNat_of_nonneg (by omega)] at he
  exact he.symm

omit [Finite k] in
private theorem first_order {v : k⸨X⸩} (hv : 1 < (v - X₀).orderTop) : v.order = 1 := by
  have hx : (X₀).orderTop = 1 := orderTop_single one_ne_zero
  have he := orderTop_add_eq_left (hx.trans_lt hv)
  rw [add_sub_cancel, hx] at he
  have hv0 : v ≠ 0 := by intro h; simp [h] at he
  rwa [← order_eq_orderTop_of_ne_zero hv0, ← WithTop.coe_one, WithTop.coe_eq_coe] at he

variable (k) in
/-- A separable formal parameter becomes a polynomial of degree prime to the
characteristic after a uniformizer change tangent to the identity. The final
equality records the exact change of differential. -/
theorem polynomial_approx (p : ℕ) [CharP k p] (T : k⸨X⸩) (hT : 0 < T.order)
    (hd : LaurentSeries.derivative k T ≠ 0) :
    ∃ (v : k⸨X⸩) (P : k[X]), v.order = 1 ∧ 1 < (v - X₀).orderTop ∧
      P.coeff 0 = 0 ∧ ¬ p ∣ P.natDegree ∧ Polynomial.aeval v P = T ∧
      LaurentSeries.derivative k T =
        Polynomial.aeval v (Polynomial.derivative P) * LaurentSeries.derivative k v := by
  obtain ⟨d, hD⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff k⸨X⸩).mpr hd)
  have hd0 : 0 ≤ d := by
    have he := (depth_iff 0 _).mpr ((AtLeast.of_order T).derivative.weaken (by omega))
    rwa [mem_lattice, ← hD, WithTop.coe_le_coe] at he
  obtain ⟨P, hP, hp, he⟩ := truncate p T hT (2 * d + 1).toNat
  rw [show (↑(2 * d + 1).toNat + 1 : ℤ) = 2 * d + 2 by omega] at he
  have hD' : ord k⸨X⸩ (Polynomial.aeval X₀ (Polynomial.derivative P)) = (d : WithTop ℤ) := by
    have hdiff := ((depth_iff _ _).mp he).derivative
    rw [map_sub, derivative_eval, derivative_X, mul_one] at hdiff
    have hmem := neg_mem ((depth_iff _ _).mpr hdiff)
    rw [neg_sub] at hmem
    exact ord_congr hD.symm hmem (by omega)
  obtain ⟨v, hv, hvP⟩ := hensel P T X₀ d hd0 integral_parameter hD' he
  have hv' : 1 < (v - X₀).orderTop :=
    lt_of_lt_of_le (show (1 : WithTop ℤ) < ↑(d + 2 : ℤ) by
      exact WithTop.coe_lt_coe.mpr (by omega)) ((depth_iff _ _).mp hv)
  refine ⟨v, P, first_order hv', hv', hP, hp, hvP, ?_⟩
  exact (congrArg (LaurentSeries.derivative k) hvP.symm).trans (derivative_eval P v)

end
end GL3LLC.Fourier
