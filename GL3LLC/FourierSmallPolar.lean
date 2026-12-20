import GL3LLC.WittStandard
import GL3LLC.WittLength

/-!
# Length-one polar forms at Swan one and two

A nonzero lower Witt coordinate has weight at least three. In the two
smaller weights only the last coordinate remains. Its two possible
negative exponents give the explicit Artin–Schreier phase and critical
coefficient used in the exceptional component.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open HahnSeries Fourier

noncomputable section

variable {k : Type} [Field k] {n l : ℕ}

/-- A polar representative of positive weight below three is a
Verschiebung of one Laurent series. -/
theorem small_eq_last (a : Vector k n) (ha : Standard a)
    (hp : 0 < weight a) (hs : weight a < 3) :
    ∃ f : k⸨X⸩, a = last n f ∧ Polar f ∧ f.order = -(weight a : ℤ) := by
  have hl : lowerWeight a = 0 := by
    have h₁ := lowerWeight_le a
    have h₂ := lowerWeight_dvd a
    omega
  refine ⟨a.coeff (Fin.last n), ?_, ha _, order_last_of_lowerWeight_lt a (by omega)⟩
  ext1 i
  by_cases hi : i = Fin.last n
  · rw [hi, last_coeff_last]
  rw [last_coeff_of_ne _ _ _ hi]
  by_contra hn
  have hle : termWeight a i ≤ lowerWeight a := Finset.le_sup ((mem_lower i).mpr hi)
  have hpos := termWeight_pos a ha i hn
  omega

private theorem small_coeff_zero (f : k⸨X⸩) (hf : Polar f) (j : ℤ)
    (hj : j < f.order ∨ 0 ≤ j) : f.coeff j = 0 := by
  rcases hj with h | h
  · exact coeff_eq_zero_of_lt_order h
  exact by_contra fun hn => h.not_gt (hf j hn).1

private theorem leading_nonzero (f : k⸨X⸩) (j : ℤ) (ho : f.order = j) (hj : j < 0) :
    f.coeff j ≠ 0 := by
  rw [← ho, Ne, coeff_order_eq_zero]
  intro h
  rw [h, order_zero] at ho
  omega

theorem small_polar_one (a : Vector k n) (ha : Standard a) (hw : weight a = 1) :
    ∃ g : kˣ, a = last n (single (-1) (g : k)) ∧
      critical a 1 = -single (-1) (g : k) := by
  obtain ⟨f, he, hf, ho⟩ := small_eq_last a ha (by omega) (by omega)
  rw [hw, Nat.cast_one] at ho
  let g := Units.mk0 _ (leading_nonzero f (-1) ho (by decide))
  have hform : f = single (-1) (g : k) := by
    ext j
    by_cases hj : j = -1
    · rw [hj, coeff_single_same]
      rfl
    rw [coeff_single_of_ne hj, small_coeff_zero f hf j (by omega)]
  refine ⟨g, he.trans (congrArg (last n) hform), ?_⟩
  rw [he, hform, critical, D_last, Nat.cast_one, div_one]
  change euler k _ = _
  rw [euler_single, Int.cast_neg, Int.cast_one, neg_one_mul, single_neg]

variable [CharP k 3]

theorem small_polar_two (a : Vector k n) (ha : Standard a) (hw : weight a = 2) :
    ∃ (g₀ : kˣ) (g₁ : k), a = last n (single (-2) (g₀ : k) + single (-1) g₁) ∧
      critical a 2 = -single (-2) (g₀ : k) + single (-1) g₁ := by
  obtain ⟨f, he, hf, ho⟩ := small_eq_last a ha (by omega) (by omega)
  rw [hw, Nat.cast_ofNat] at ho
  let g₀ := Units.mk0 _ (leading_nonzero f (-2) ho (by decide))
  let g₁ := f.coeff (-1)
  have hform : f = single (-2) (g₀ : k) + single (-1) g₁ := by
    ext j
    rw [coeff_add]
    by_cases h₂ : j = -2
    · rw [h₂, coeff_single_same, coeff_single_of_ne (by decide : (-2 : ℤ) ≠ -1), add_zero]
      rfl
    rw [coeff_single_of_ne h₂, zero_add]
    by_cases h₁ : j = -1
    · rw [h₁, coeff_single_same]
    rw [coeff_single_of_ne h₁, small_coeff_zero f hf j (by omega)]
  refine ⟨g₀, g₁, he.trans (congrArg (last n) hform), ?_⟩
  have h₂ : (2 : k⸨X⸩) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq _ 3]; decide)
  have heuler (x y : k⸨X⸩) : euler k (x + y) = euler k x + euler k y := by
    rw [euler, euler, euler, map_add, mul_add]
  rw [he, hform, critical, D_last, Nat.cast_ofNat, div_eq_iff h₂]
  change euler k _ = _
  rw [heuler, euler_single, euler_single, Int.cast_neg, Int.cast_neg, Int.cast_ofNat,
    Int.cast_one, neg_one_mul, single_neg, neg_mul, single_neg]
  have hh (j : ℤ) (x : k) : single j (2 * x) = (2 : k⸨X⸩) * single j x := by
    rw [two_mul, single_add, two_mul]
  have h₃ : (3 : k⸨X⸩) = 0 := CharP.cast_eq_zero _ 3
  rw [hh]
  linear_combination -(single (-1) g₁) * h₃

variable [Finite k]

private theorem raise_length (a : Vector k n) (Γ : ContinuousQuasiChar k⸨X⸩)
    (ha : Standard a) (hra : Represents a Γ) (N : ℕ) (hN : n ≤ N) :
    ∃ b : Vector k N, Standard b ∧ Represents b Γ ∧ D b = D a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨extend d a, (standard_extend_iff _ _).mpr ha, ?_, D_extend _ _⟩
  rwa [Represents, character_extend]

/-- Two standard polar representatives of the same character have the
same critical value, even if their lengths are different. -/
theorem critical_eq_of_represents (a : Vector k n) (b : Vector k l)
    (Γ : ContinuousQuasiChar k⸨X⸩) (ha : Standard a) (hb : Standard b)
    (hra : Represents a Γ) (hrb : Represents b Γ) (m : ℕ) :
    critical a m = critical b m := by
  obtain ⟨x,hx,hrx,hDx⟩ := raise_length a Γ ha hra (n+l) (by omega)
  obtain ⟨y,hy,hry,hDy⟩ := raise_length b Γ hb hrb (n+l) (by omega)
  have he := standard_separates x y hx hy fun u hu =>
    ((represents_iff _ _).mp hrx u hu).symm.trans ((represents_iff _ _).mp hry u hu)
  rw [critical, critical, ← hDx, he, hDy]

/-- The unique length-one representative of a character of Swan one
or two is obtained by removing the leading zeros of its Witt vector. -/
theorem length_one_representative (Γ : ContinuousQuasiChar k⸨X⸩)
    (hsmall : sw Γ = 1 ∨ sw Γ = 2) :
    ∃! a : Vector k 0, Standard a ∧ Represents a Γ := by
  obtain ⟨a, ⟨ha, _, hr⟩, _⟩ := standard_representative Γ
  have hw := hr.weight_eq ha
  obtain ⟨f, he, hf, _⟩ := small_eq_last a ha (by omega) (by omega)
  have hs : Standard (last 0 f) := by
    intro i
    rw [show i = Fin.last 0 by apply Fin.ext; simp only [Fin.val_last]; omega, last_coeff_last]
    exact hf
  have hh : Represents (last 0 f) Γ := by
    rw [he, Represents, character_last] at hr
    rwa [Represents, character_last]
  refine ⟨last 0 f, ⟨hs, hh⟩, ?_⟩
  rintro b ⟨hb, hrb⟩
  exact standard_separates b _ hb hs fun u hu =>
    ((represents_iff _ _).mp hrb u hu).symm.trans ((represents_iff _ _).mp hh u hu)

/-- Equality with the Artin–Schreier character on the principal units. -/
theorem represents_last_iff (f : k⸨X⸩) (Γ : ContinuousQuasiChar k⸨X⸩) :
    Represents (last n f) Γ ↔ ∀ u ∈ unitFiltration k⸨X⸩ 1, Γ u = asChar k f u := by
  rw [represents_iff, character_last]

theorem polar_one (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = 1) :
    ∃ g : kˣ,
      let a := last 0 (single (-1) (g : k))
      Standard a ∧ Represents a Γ ∧ critical a 1 = -single (-1) (g : k) := by
  obtain ⟨a, ⟨ha, hr⟩, _⟩ := length_one_representative Γ (.inl hΓ)
  obtain ⟨g, he, hc⟩ := small_polar_one a ha ((hr.weight_eq ha).trans hΓ)
  subst a
  exact ⟨g, ha, hr, hc⟩

theorem polar_two (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = 2) :
    ∃ (g₀ : kˣ) (g₁ : k),
      let a := last 0 (single (-2) (g₀ : k) + single (-1) g₁)
      Standard a ∧ Represents a Γ ∧ critical a 2 = -single (-2) (g₀ : k) + single (-1) g₁ := by
  obtain ⟨a, ⟨ha, hr⟩, _⟩ := length_one_representative Γ (.inr hΓ)
  obtain ⟨g₀, g₁, he, hc⟩ := small_polar_two a ha ((hr.weight_eq ha).trans hΓ)
  subst a
  exact ⟨g₀, g₁, ha, hr, hc⟩

end

end GL3LLC.WittPolar
