import GL3LLC.CloseFieldData

/-!
# Lifting a prescribed uniformizer through a truncated ring isomorphism

At level at least two a uniformizer has nilpotency index exactly the
level. Conversely every lift of a class of this index has valuation one.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}

/-- An intrinsic test for the reduction of a uniformizer. -/
theorem ord_one_iff_reduction_powers (hn : 2 ≤ n) (x : ringOfIntegers F) :
    ord F (x : F) = 1 ↔
      reduce F n x ^ n = 0 ∧ reduce F n x ^ (n - 1) ≠ 0 := by
  by_cases hx : (x : F) = 0
  · have hz : x = 0 := Subtype.ext hx
    simp [hz, show n - 1 ≠ 0 by omega]
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hx)
  have hpow (j : ℕ) : reduce F n x ^ j = 0 ↔ (n : ℤ) ≤ (j : ℤ) * d := by
    rw [← map_pow, ← map_zero (reduce F n), reduce_eq_iff, Subring.coe_zero, sub_zero,
      Subring.coe_pow, mem_lattice, ord_pow, ← hd, ← WithTop.coe_nsmul, nsmul_eq_mul,
      WithTop.coe_le_coe]
  rw [← hd, ← WithTop.coe_one, WithTop.coe_eq_coe, hpow, ne_eq, hpow]
  constructor
  · rintro rfl
    simp only [mul_one]
    omega
  · rintro ⟨hl,hu⟩
    have hpos : 0 < d := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) h
      omega
    by_contra h
    have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ d by omega)
      (Int.natCast_nonneg (n-1))
    omega

/-- The image of the reduction of a uniformizer lifts to a uniformizer. -/
theorem ord_one_of_matching_reduction (σ : Trunc F n ≃+* Trunc K n) (hn : 2 ≤ n)
    (x : ringOfIntegers F) (y : ringOfIntegers K) (hx : ord F (x : F) = 1)
    (he : σ (reduce F n x) = reduce K n y) : ord K (y : K) = 1 := by
  rw [ord_one_iff_reduction_powers hn] at hx ⊢
  rw [← he, ← map_pow σ, ← map_pow σ, hx.1, map_zero]
  exact ⟨rfl, fun h => hx.2 (σ.injective (h.trans (map_zero σ).symm))⟩

/-- Any truncated ring isomorphism at level at least two extends to a
proximity with the prescribed uniformizer on the left. -/
theorem exists_proximity (σ : Trunc F n ≃+* Trunc K n) (hn : 2 ≤ n)
    (π : Fˣ) (hπ : ord F (π : F) = 1) :
    ∃ C : Proximity F K n, C.iso = σ ∧ C.leftUnit = π := by
  let x : ringOfIntegers F := ⟨(π : F), (ord_nonneg_iff_mem_integer F _).mp (by rw [hπ]; simp)⟩
  obtain ⟨y,hy⟩ := reduce_surjective K n (σ (reduce F n x))
  have ho := ord_one_of_matching_reduction σ hn x y hπ hy.symm
  exact ⟨⟨x,y,hπ,ho,σ,hy.symm⟩,rfl,Units.ext rfl⟩

end GL3LLC.CloseFields
