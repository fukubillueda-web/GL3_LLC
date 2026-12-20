import GL3LLC.AdaptedPerturbation
import GL3LLC.DepressedPolynomial
import GL3LLC.DepressedCompanion
import GL3LLC.MinimalCubicDerivative

/-!
# The coefficients of the boundary companion

The derivative is a sum of three terms with distinct orders mod three.
This gives both trace bounds, including the strict improvement for the
linear term when m = 2w. At equality only the constant term of the
derivative can attain its order.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData CubicTwistResidue

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (hp : ¬ 3 ∣ m) (w : ℕ) (hdiff : A.HasDifferent w)
  (hchar : residueCharacteristic F = 3)

noncomputable abbrev tr := Algebra.trace F A.E A.β
noncomputable abbrev N := Algebra.norm F A.β

theorem beta_order : ord A.E A.β = ((-(m:ℤ) : ℤ) : WithTop ℤ) := A.order

theorem norm_order : ord F A.N = ((-(m:ℤ)):WithTop ℤ) := by
  rw [N, ord_norm, A.res, one_smul, A.order]

include hp hdiff in
theorem derivative_order [Algebra.IsSeparable F A.E] :
    ord A.E (3 * A.β ^ 2 - 2 * algebraMap F A.E A.tr * A.β +
      algebraMap F A.E A.second) = (((w:ℤ)-2*m : ℤ) : WithTop ℤ) := by
  rw [tr, ← A.derivative_eval hp]
  exact MinimalCubicDerivative.ord_derivative F A.E A.degree A.res w A.pi
    A.uniformizer hdiff m hp A.β A.order

include hp hdiff hchar in
theorem lower_bounds [Algebra.IsSeparable F A.E] :
    algebraMap F A.E A.tr ∈ lattice A.E ((w:ℤ)-m) ∧
    algebraMap F A.E A.second ∈ lattice A.E ((w:ℤ)-2*m) := by
  let a : Fin 3 → F := ![A.second, -2*A.tr, 3]
  have hsum : (∑ i, a i • A.β ^ i.val) ∈ lattice A.E ((w:ℤ)-2*m) := by
    have he : (∑ i, a i • A.β ^ i.val) = 3 * A.β ^ 2 -
        2 * algebraMap F A.E A.tr * A.β + algebraMap F A.E A.second := by
      rw [Fin.sum_univ_three]
      change A.second • A.β^0 + (-2 * A.tr) • A.β^1 + (3:F) • A.β^2 = _
      simp only [Algebra.smul_def, map_mul, map_neg, map_ofNat, pow_zero, pow_one]
      ring
    rw [he, mem_lattice, A.derivative_order hp w hdiff]
  have ht := StrictLayerTransfer.terms_mem F A.E A.degree A.res m hp A.β A.order a _ hsum
  constructor
  · have h := ht 1
    have ho2 : ord F (2:F) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
        (by rw [hchar]; norm_num)
    have h2 : ord A.E (-2:A.E) = 0 := by
      rw [ord_neg, ← map_ofNat (algebraMap F A.E) 2, ord_algebraMap, ho2, smul_zero]
    change (-(2:F)*A.tr) • A.β ^ (1:ℕ) ∈ _ at h
    rw [Algebra.smul_def, map_mul, map_neg, map_ofNat, pow_one, mem_lattice,
      ord_mul, ord_mul, h2, zero_add, A.beta_order] at h
    rw [mem_lattice]
    obtain htop | ⟨z, hz⟩ := eq_or_ne (ord A.E (algebraMap F A.E A.tr)) ⊤ |>.imp_right
      WithTop.ne_top_iff_exists.mp
    · rw [htop]; exact le_top
    · rw [← hz, ← WithTop.coe_add, WithTop.coe_le_coe] at h
      rw [← hz, WithTop.coe_le_coe]
      omega
  · simpa [a, Algebra.smul_def] using ht 0

include hp hdiff hchar in
theorem trace_bound [Algebra.IsSeparable F A.E] (hboundary : m ≤ 2*w) :
    algebraMap F A.E A.tr ∈ lattice A.E (adaptedDepth m) := by
  have hb := (A.lower_bounds hp w hdiff hchar).1
  by_cases h : A.tr = 0
  · simp [h]
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr h)
  rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res, ← hz,
    ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hb ⊢
  unfold adaptedDepth
  omega

variable [CharZero F] (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ))

omit [CharZero F] in
include he in
theorem three_beta_sq :
    ord A.E (3 * A.β ^ 2) = ((3*e-2*m:ℤ) : WithTop ℤ) := by
  rw [ord_mul, ← map_ofNat (algebraMap F A.E) 3, ord_algebraMap, he,
    ramification_three F A.E A.degree A.res, ord_pow, A.beta_order, ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe]
  simp only [nsmul_eq_mul]
  ring

include he hdiff hp hchar in
theorem small_level (hboundary : m ≤ 2*w) : (m:ℤ) < 6*e := by
  obtain ⟨e', d, he', hd, _, hb, _⟩ := CubicDifferent.cubic_different_norm_depth F A.E
    A.degree A.res hchar (by norm_num) A.pi A.uniformizer
  have h1 : e' = e := WithTop.coe_injective (he'.symm.trans he)
  have h2 : d = (w:ℤ)+2 := WithTop.coe_injective (hd.symm.trans hdiff)
  omega

include he hdiff hp hchar in
theorem second_exact (hm : m = 2*w) :
    ord F A.second = ((-(w:ℤ) : ℤ) : WithTop ℤ) := by
  have ht := A.trace_bound hp w hdiff hchar hm.le
  have hsmall := A.small_level hp w hdiff hchar e he hm.le
  have h2 : (2:A.E) ∈ lattice A.E 0 := by
    apply (mem_lattice_zero_iff A.E).mpr
    exact ofNat_mem _ _
  have hβ : A.β ∈ lattice A.E (-(m:ℤ)) := (mem_lattice A.E).mpr A.order.ge
  have ht' := mul_mem_lattice A.E (mul_mem_lattice A.E h2 ht) hβ
  have h3 : 3 * A.β ^ 2 ∈ lattice A.E (1-3*(w:ℤ)) := by
    rw [mem_lattice, A.three_beta_sq e he, WithTop.coe_le_coe]; omega
  have hsum := sub_mem_lattice A.E h3 (lattice_antitone A.E
    (show 1-3*(w:ℤ) ≤ 0 + adaptedDepth m + -(m:ℤ) by unfold adaptedDepth; omega) ht')
  have hs := (A.lower_bounds hp w hdiff hchar).2
  have hd := A.derivative_order hp w hdiff
  have hbad : algebraMap F A.E A.second ∉ lattice A.E (1-3*(w:ℤ)) := by
    intro h
    have h' := add_mem_lattice A.E hsum h
    rw [mem_lattice, hd, WithTop.coe_le_coe] at h'
    omega
  by_cases h0 : A.second = 0
  · exact False.elim (hbad (by simp [h0]))
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr h0)
  rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res, ← hz,
    ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hs
  rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res, ← hz,
    ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hbad
  rw [← hz, WithTop.coe_eq_coe]
  omega

variable (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))

/-- A single lifted digit at level −w. -/
noncomputable def liftSecond (z : ResidueField F) : F :=
  (teichmuller F z : F) * (ϖ:F)^(-(w:ℤ))

omit [CharZero F] in
include hϖ in
theorem liftSecond_spec (s : F) (hs : ord F s = ((-(w:ℤ):ℤ) : WithTop ℤ)) :
    ∃ z : ResidueField F, z ≠ 0 ∧
      ord F (liftSecond w ϖ z) = ((-(w:ℤ):ℤ) : WithTop ℤ) ∧
      s - liftSecond w ϖ z ∈ lattice F (1-w) := by
  let u := leadingUnit F ϖ hϖ w s hs
  let z := residueMap F u
  have hz : z ≠ 0 := by
    rw [show z = residueMap F u from rfl, Ne, residueMap_eq_zero_iff, mem_lattice]
    change ¬ ((1:ℤ):WithTop ℤ) ≤ ord F (s*(ϖ:F)^w)
    rw [ord_mul, hs, ord_pow, ord_uniformizer F hϖ]
    norm_cast
    simp
  refine ⟨z, hz, StationaryActualBetaOrder.teichmuller_uniformizer_zpow_order
    F w ϖ hϖ z hz, ?_⟩
  have h : s*(ϖ:F)^w - (teichmuller F z:F) ∈ lattice F 1 :=
    (residueMap_eq_residueMap_iff F u (teichmuller F z)).mp (residueMap_teichmuller F z).symm
  have hp : ord F ((ϖ:F)^w) = ((w:ℤ):WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer F hϖ]
    simp
  have hd := (div_mem_lattice_iff F ((ϖ:F)^w) _ w (1-w) hp).mpr
    (by rw [show (w:ℤ)+(1-w) = 1 by omega]; exact h :
      s*(ϖ:F)^w - (teichmuller F z:F) ∈ lattice F ((w:ℤ)+(1-w)))
  rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hϖ.ne_zero)] at hd
  simpa only [liftSecond, zpow_neg, zpow_natCast, div_eq_mul_inv] using hd

include hp hdiff hchar he hϖ in
/-- Below the threshold delete the second coefficient. At equality
retain its leading digit, which is the unique obstruction at the jump. -/
theorem choose_second (hb : m ≤ 2*w) :
    ∃ s₀ : F, algebraMap F A.E (A.second - s₀) ∈ lattice A.E (adaptedDepth m - m) ∧
      ((s₀ = 0 ∧ m < 2*w) ∨
       (m = 2*w ∧ ord F s₀ = ((-(w:ℤ):ℤ) : WithTop ℤ) ∧
        ∃ z : ResidueField F, z ≠ 0 ∧ s₀ = liftSecond w ϖ z)) := by
  rcases hb.eq_or_lt with heq | hlt
  · obtain ⟨z, hz, ho, hc⟩ := liftSecond_spec w ϖ hϖ A.second
      (A.second_exact hp w hdiff hchar e he heq)
    refine ⟨_, ?_, .inr ⟨heq, ho, z, hz, rfl⟩⟩
    rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res]
    have h := (mem_lattice F).mp hc
    have h3 := nsmul_le_nsmul_right h 3
    rw [← WithTop.coe_nsmul, nsmul_eq_mul] at h3
    apply le_trans _ h3
    rw [WithTop.coe_le_coe]
    unfold adaptedDepth
    omega
  · refine ⟨0, ?_, .inl ⟨rfl, hlt⟩⟩
    rw [sub_zero]
    exact lattice_antitone A.E (by unfold adaptedDepth; omega)
      (A.lower_bounds hp w hdiff hchar).2

include hp hchar he in
/-- The different of a depressed parameter, obtained directly from
the two terms of its derivative. -/
theorem depressed_different (N s : F)
    (hrel : A.β^3 + algebraMap F A.E s * A.β = algebraMap F A.E N)
    (hsmall : (m:ℤ) < 6*e) :
    (s = 0 → ∃ u, A.HasDifferent u ∧ (u:ℤ) = 3*e) ∧
    (∀ h : ℕ, m = 2*h → ord F s = ((-(h:ℤ):ℤ) : WithTop ℤ) → A.HasDifferent h) := by
  obtain ⟨v, _, hd⟩ := CubicWildDifferent.exists_w F A.E A.degree A.res hchar A.pi A.uniformizer
  have hv := MinimalCubicDerivative.ord_derivative F A.E A.degree A.res v A.pi A.uniformizer
    hd m hp A.β A.order
  rw [A.depressed_derivative_eval hp N s hrel] at hv
  constructor
  · intro hs
    rw [hs, map_zero, add_zero, A.three_beta_sq e he, WithTop.coe_eq_coe] at hv
    exact ⟨v, hd, by omega⟩
  · intro h hm hs
    have ho : ord A.E (algebraMap F A.E s) = ((3 * -(h:ℤ):ℤ):WithTop ℤ) := by
      rw [ord_algebraMap, ramification_three F A.E A.degree A.res, hs, ← WithTop.coe_nsmul,
        nsmul_eq_mul]
      norm_num
    have hlt : ord A.E (algebraMap F A.E s) < ord A.E (3*A.β^2) := by
      rw [ho, A.three_beta_sq e he, WithTop.coe_lt_coe]; omega
    rw [ord_add_eq_min A.E hlt.ne', min_eq_right hlt.le, ho, WithTop.coe_eq_coe] at hv
    exact (show v = h by omega) ▸ (show A.HasDifferent v from hd)

end GL3LLC.CubicParameter
