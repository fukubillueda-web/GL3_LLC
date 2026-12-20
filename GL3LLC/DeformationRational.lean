import GL3LLC.DeformationSpecialization

/-!
# Rational Laurent germs in the cubic deformation

The standard Witt coordinates have only finitely many nonzero terms.
Their differential and the specialized critical coefficient are rational
functions of the source variable. The deformed target is the quotient
of a monomial by this coefficient.
-/

open scoped LaurentSeries Polynomial RatFunc

namespace GL3LLC.Fourier

open WittPolar

noncomputable section

variable {k K : Type} [Field k] [Field K] {n : ℕ}

/-- A Laurent series coming from a rational function in the same variable. -/
def Rational (t : k⸨X⸩) : Prop :=
  ∃ f : RatFunc k, algebraMap (RatFunc k) k⸨X⸩ f = t

namespace Rational

variable {x y : k⸨X⸩}

theorem zero : Rational (0 : k⸨X⸩) := ⟨0, map_zero _⟩

theorem one : Rational (1 : k⸨X⸩) := ⟨1, map_one _⟩

theorem natCast (m : ℕ) : Rational (m : k⸨X⸩) := ⟨m, map_natCast _ m⟩

theorem add (hx : Rational x) (hy : Rational y) : Rational (x + y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨f + g, map_add _ _ _⟩

theorem neg (hx : Rational x) : Rational (-x) := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨-f, map_neg _ _⟩

theorem sub (hx : Rational x) (hy : Rational y) : Rational (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : Rational x) (hy : Rational y) : Rational (x * y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨f * g, map_mul _ _ _⟩

theorem pow (hx : Rational x) (n : ℕ) : Rational (x ^ n) := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨f ^ n, map_pow _ _ n⟩

theorem zpow (hx : Rational x) (j : ℤ) : Rational (x ^ j) := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨f ^ j, map_zpow₀ _ _ j⟩

theorem inv (hx : Rational x) : Rational x⁻¹ := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨f⁻¹, map_inv₀ _ _⟩

theorem div (hx : Rational x) (hy : Rational y) : Rational (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem sum {ι : Type} (s : Finset ι) (f : ι → k⸨X⸩)
    (hf : ∀ i ∈ s, Rational (f i)) : Rational (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem poly_C (c : k) :
    algebraMap k[X] k⸨X⸩ (Polynomial.C c) = HahnSeries.C c := by
  rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) k⸨X⸩]
  simpa only [Polynomial.coe_C, PowerSeries.coe_C] using! (RatFunc.coe_coe (Polynomial.C c)).symm

theorem constant (c : k) : Rational (algebraMap k k⸨X⸩ c) := by
  refine ⟨algebraMap k[X] (RatFunc k) (Polynomial.C c), ?_⟩
  rw [← IsScalarTower.algebraMap_apply, poly_C, LaurentSeries.algebraMap_apply]

theorem single (j : ℤ) (c : k) : Rational (HahnSeries.single j c) := by
  have h : Rational (HahnSeries.single (1 : ℤ) (1 : k)) := ⟨RatFunc.X, RatFunc.coe_X⟩
  have hc := (constant c).mul (h.zpow j)
  rwa [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, ← RatFunc.single_zpow,
    HahnSeries.single_mul_single, zero_add, mul_one] at hc

private theorem map_single (f : k →+* K) (j : ℤ) (c : k) :
    WittLift.map f (HahnSeries.single j c) = HahnSeries.single j (f c) := by
  ext i
  rw [WittLift.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split <;> simp

private theorem map_poly (f : k →+* K) (p : k[X]) :
    Rational (WittLift.map f (algebraMap k[X] k⸨X⸩ p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | monomial n c =>
    have hX : algebraMap k[X] k⸨X⸩ Polynomial.X = HahnSeries.single 1 1 := by
      rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) k⸨X⸩,
        RatFunc.algebraMap_X, RatFunc.coe_X]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, poly_C, hX,
      HahnSeries.C_apply, map_mul, map_pow, map_single, map_single]
    exact (single _ _).mul ((single _ _).pow _)

/-- Rationality is preserved by coefficient-field extension. -/
theorem map (hx : Rational x) (f : k →+* K) : Rational (WittLift.map f x) := by
  obtain ⟨r, rfl⟩ := hx
  induction r using RatFunc.induction_on' with
  | _ p q _ =>
    rw [RatFunc.mk_eq_div, RatFunc.algebraMap_apply_div, map_div₀]
    exact (map_poly f p).div (map_poly f q)

/-- A uniform upper bound on the support leaves just a finite Laurent sum. -/
theorem of_upper_bound (t : k⸨X⸩) (b : ℤ) (hb : ∀ i, b ≤ i → t.coeff i = 0) :
    Rational t := by
  have ht : t = ∑ j ∈ Finset.Ico t.order b, HahnSeries.single j (t.coeff j) := by
    ext i
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single i, HahnSeries.coeff_single_same]
    · intro j _ hji
      rw [HahnSeries.coeff_single, if_neg hji.symm]
    intro hi
    rw [HahnSeries.coeff_single_same]
    by_cases h : i < t.order
    · exact HahnSeries.coeff_eq_zero_of_lt_order h
    exact hb i (by rw [Finset.mem_Ico] at hi; omega)
  rw [ht]
  exact sum _ _ fun j _ => single _ _

end Rational

theorem rational_polar {t : k⸨X⸩} (ht : Polar t) : Rational t :=
  Rational.of_upper_bound t 0 fun j hj => by
    by_contra hn
    exact (ht j hn).1.not_ge hj

theorem rational_derivative_polar {t : k⸨X⸩} (ht : Polar t) :
    Rational (LaurentSeries.derivative k t) := by
  apply Rational.of_upper_bound _ (-1)
  intro j hj
  have hh : t.coeff (j + 1) = 0 := by
    by_contra hn
    exact (ht _ hn).1.not_ge (by omega)
  rw [LaurentSupport.derivative_coeff, hh, mul_zero]

theorem rational_monomial (m : ℕ) (c : kˣ) : Rational (criticalB m c) :=
  Rational.single _ _

theorem rational_D (a : WittPolar.Vector k n) (ha : Standard a) : Rational (D a) := by
  rw [D_eq_sum]
  exact Rational.sum _ _ fun i _ =>
    ((rational_polar (ha i)).pow _).mul (rational_derivative_polar (ha i))

theorem rational_critical (a : WittPolar.Vector k n) (m : ℕ) (ha : Standard a) :
    Rational (critical a m) :=
  ((Rational.single _ _).mul (rational_D a ha)).div (Rational.natCast m)

theorem rational_criticalT (a : WittPolar.Vector k n) (m : ℕ) (c : kˣ) (ha : Standard a) :
    Rational (criticalT a m c) :=
  (rational_monomial m c).div (rational_critical a m ha)

theorem rational_deformedBeta (a : WittPolar.Vector k n) (m e l : ℕ)
    (ha : Standard a) (f : k[X] →+* K) :
    Rational (WittLift.map f (deformedBeta a m e l)) := by
  rw [deformedBeta_eq_familyBeta, familyBeta_specialize]
  exact ((rational_critical a m ha).map _).sub (Rational.single _ _)

theorem rational_deformedT [CharP k 3] (a : WittPolar.Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (f : k[X] →+* K) : Rational (WittLift.map f (deformedT a m e l c)) := by
  obtain ⟨g, hg⟩ := exists_critical_leading a m ha hm hpos hp
  have hn := ((deformedBeta_isUnit a m e l ha hm hpos hp).map (WittLift.map f)).ne_zero
  have he : WittLift.map f (deformedT a m e l c) =
      HahnSeries.single (3 - (m : ℤ)) (f (Polynomial.C (c : k))) /
        WittLift.map f (deformedBeta a m e l) :=
    (eq_div_iff hn).mpr (familyT_specialize _ _ _ _ _ g
      (order_critical a m ha hm (by omega) hp) hg f).2
  rw [he]
  exact (Rational.single _ _).div (rational_deformedBeta a m e l ha f)

end
end GL3LLC.Fourier
