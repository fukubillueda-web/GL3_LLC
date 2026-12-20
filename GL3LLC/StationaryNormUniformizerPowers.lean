import GL3LLC.MixedStrictStability

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryNormUniformizerPowers

/-! Field-valued finite Laurent expansions for replacing the norm of a
uniformizer by its cube. The integer-power estimate reuses the existing
principal-unit power congruence, including its negative-power case. -/

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

private theorem uniformizer_zpow_mem_lattice
    (pi : E) (hpi : ord E pi = (1 : WithTop ℤ)) (k : ℤ) :
    pi ^ k ∈ lattice E k := by
  rw [mem_lattice, ord_zpow, hpi]
  cases k with
  | ofNat n => simp
  | negSucc n =>
      rw [negSucc_zsmul]
      simp [Int.negSucc_eq]

/-- A relative norm/uniformizer error of positive depth `w` gives an error
of depth `3*k+w` for every integer exponent, including negative exponents. -/
theorem norm_uniformizer_zpow_sub_mem_lattice
    (rho pi : E) (w : ℤ) (hw : 0 < w)
    (hpi : ord E pi = (1 : WithTop ℤ))
    (hclose : rho / pi ^ 3 - 1 ∈ lattice E w) (k : ℤ) :
    rho ^ k - pi ^ (3 * k) ∈ lattice E (3 * k + w) := by
  have hpi0 : pi ≠ 0 := (ord_ne_top_iff E).mp (by simp [hpi])
  have hpos : (0 : WithTop ℤ) < ord E (rho / pi ^ 3 - 1) :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hw) hclose
  have hunit : ord E (rho / pi ^ 3) = 0 := by
    have hne : ord E (rho / pi ^ 3 - 1) ≠ ord E (1 : E) := by
      simpa using ne_of_gt hpos
    rw [show rho / pi ^ 3 = (rho / pi ^ 3 - 1) + 1 by ring,
      ord_add_eq_min E hne, ord_one, min_eq_right (le_of_lt hpos)]
  have hpow : (rho / pi ^ 3) ^ k - 1 ∈ lattice E w :=
    MixedStrictStability.congruentAtDepth_zpow_of_unit
      E (rho / pi ^ 3) w hunit hclose k
  have hcube : (pi ^ (3 : ℕ)) ^ k = pi ^ (3 * k) := by
    rw [← zpow_natCast pi 3, ← zpow_mul]
    norm_num
  have hfactor : rho = (rho / pi ^ 3) * pi ^ 3 := by
    field_simp
  have hrhok : rho ^ k = (rho / pi ^ 3) ^ k * pi ^ (3 * k) :=
    calc
      rho ^ k = ((rho / pi ^ 3) * pi ^ 3) ^ k :=
        congrArg (fun x : E => x ^ k) hfactor
      _ = (rho / pi ^ 3) ^ k * pi ^ (3 * k) := by rw [mul_zpow, hcube]
  have hdiff : rho ^ k - pi ^ (3 * k) =
      pi ^ (3 * k) * ((rho / pi ^ 3) ^ k - 1) := by
    rw [hrhok]
    ring
  rw [hdiff]
  exact mul_mem_lattice E (uniformizer_zpow_mem_lattice E pi hpi (3 * k)) hpow

/-- Evaluating the same finite Laurent expression at `rho` and at `pi^3`
changes it by depth at least `-3*d+w`, provided all exponents are at least
`-d` and all coefficients belong to the valuation ring. -/
theorem finite_laurent_norm_replacement
    (rho pi : E) (w d : ℤ) (hw : 0 < w)
    (hpi : ord E pi = (1 : WithTop ℤ))
    (hclose : rho / pi ^ 3 - 1 ∈ lattice E w)
    (s : Finset ℤ) (a : ℤ → ringOfIntegers E)
    (hexp : ∀ k ∈ s, -d ≤ k) :
    (∑ k ∈ s, (a k : E) * rho ^ k) -
        (∑ k ∈ s, (a k : E) * pi ^ (3 * k)) ∈
      lattice E (-3 * d + w) := by
  rw [← Finset.sum_sub_distrib]
  apply (lattice E (-3 * d + w)).sum_mem
  intro k hk
  rw [← mul_sub]
  have hp := norm_uniformizer_zpow_sub_mem_lattice E rho pi w hw hpi hclose k
  have ha : (a k : E) ∈ lattice E 0 :=
    (mem_lattice_zero_iff E).2 (a k).property
  have hterm : (a k : E) * (rho ^ k - pi ^ (3 * k)) ∈
      lattice E (3 * k + w) := by
    simpa only [zero_add] using mul_mem_lattice E ha hp
  exact lattice_antitone E (by have := hexp k hk; omega) hterm

/-- Scaling the finite Laurent norm replacement by `pi^S` gives exactly
the depth `S-3*d+w` used for the actual stationary denominator. -/
theorem finite_laurent_norm_replacement_scaled
    (rho pi : E) (w d S : ℤ) (hw : 0 < w)
    (hpi : ord E pi = (1 : WithTop ℤ))
    (hclose : rho / pi ^ 3 - 1 ∈ lattice E w)
    (s : Finset ℤ) (a : ℤ → ringOfIntegers E)
    (hexp : ∀ k ∈ s, -d ≤ k) :
    pi ^ S * (∑ k ∈ s, (a k : E) * rho ^ k) -
        pi ^ S * (∑ k ∈ s, (a k : E) * pi ^ (3 * k)) ∈
      lattice E (S - 3 * d + w) := by
  rw [← mul_sub]
  have hsum := finite_laurent_norm_replacement E rho pi w d hw hpi hclose s a hexp
  have hprod := mul_mem_lattice E (uniformizer_zpow_mem_lattice E pi hpi S) hsum
  simpa only [sub_eq_add_neg, add_assoc, neg_mul] using hprod

/-- Finitely indexed Laurent expressions, with right multiplication by
the scaling power. This form applies directly to coefficient arrays. -/
theorem finite_laurent_norm_replacement_fintype_scaled
    {I : Type*} [Fintype I]
    (rho pi : E) (w d S : ℤ) (hw : 0 < w)
    (hpi : ord E pi = (1 : WithTop ℤ))
    (hclose : rho / pi ^ 3 - 1 ∈ lattice E w)
    (a : I → ringOfIntegers E) (k : I → ℤ)
    (hexp : ∀ i, -d ≤ k i) :
    (∑ i, (a i : E) * rho ^ k i) * pi ^ S -
        (∑ i, (a i : E) * pi ^ (3 * k i)) * pi ^ S ∈
      lattice E (S - 3 * d + w) := by
  have hsum : (∑ i, (a i : E) * rho ^ k i) -
      (∑ i, (a i : E) * pi ^ (3 * k i)) ∈ lattice E (-3 * d + w) := by
    rw [← Finset.sum_sub_distrib]
    apply (lattice E (-3 * d + w)).sum_mem
    intro i hi
    rw [← mul_sub]
    have hp := norm_uniformizer_zpow_sub_mem_lattice E rho pi w hw hpi hclose (k i)
    have ha : (a i : E) ∈ lattice E 0 :=
      (mem_lattice_zero_iff E).2 (a i).property
    have hterm : (a i : E) * (rho ^ k i - pi ^ (3 * k i)) ∈
        lattice E (3 * k i + w) := by
      simpa only [zero_add] using mul_mem_lattice E ha hp
    exact lattice_antitone E (by have := hexp i; omega) hterm
  rw [← sub_mul]
  have hprod := mul_mem_lattice E hsum (uniformizer_zpow_mem_lattice E pi hpi S)
  convert hprod using 1 <;> congr 1 <;> omega

end GL3LLC.StationaryNormUniformizerPowers
