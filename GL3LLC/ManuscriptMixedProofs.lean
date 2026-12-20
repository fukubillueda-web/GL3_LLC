import GL3LLC.ManuscriptAudit

open LanglandsFirstMainLemma


/-!
# The manuscript arguments in Sections 14 and 15

The declarations below supplement the existing proofs. Their line
references use the frozen GL3_local.tex.

* Lemma 14.1 uses the scaled integral basis and discriminants.
* Proposition 14.2 uses trace ideals, the exact jump test on the pure
  companion and a Bézout uniformizer for its different.
* Proposition 15.3 uses the quartic discriminant and Frobenius sign.
* Remark 15.10 uses the two quadratic factors and the three diagonal
  eigenspaces.

Parts shared with the original formalization, including the cyclic
quotient calculation and simple character variation, use its existing
declarations.
-/

namespace GL3LLC.ManuscriptMixed

open Polynomial CubicResidueData

section Discriminant

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]

/-- An integral basis, expressed by the criterion on the coordinates
of *every* field element, including those outside the integer ring. -/
def IntegralCoordinates (b : Module.Basis (Fin 3) F E) : Prop :=
  ∀ x : E, x ∈ lattice E 0 ↔ ∀ i, b.repr x i ∈ lattice F 0

omit [ValuativeExtension F E] [Module.Finite F E] in
private theorem integral_change (b c : Module.Basis (Fin 3) F E)
    (hb : IntegralCoordinates F E b) (hc : IntegralCoordinates F E c) :
    0 ≤ ord F (b.toMatrix c).det := by
  have h (i j : Fin 3) : b.toMatrix c i j ∈ ringOfIntegers F := by
    apply (mem_lattice_zero_iff F).mp
    apply (hb (c j)).mp _ i
    rw [hc]
    intro k
    simp [Module.Basis.repr_self, Finsupp.single_apply]
    split <;> simp
  let P : Matrix (Fin 3) (Fin 3) (ringOfIntegers F) := Matrix.of fun i j => ⟨_, h i j⟩
  have he : (P.det : F) = (b.toMatrix c).det := (ringOfIntegers F).subtype.map_det P
  rw [← he]
  exact (ord_nonneg_iff_mem_integer F _).mpr P.det.property

omit [ValuativeExtension F E] [Module.Finite F E] in
private theorem integral_discriminant (b c : Module.Basis (Fin 3) F E)
    (hb : IntegralCoordinates F E b) (hc : IntegralCoordinates F E c) :
    ord F (Algebra.discr F c) = ord F (Algebra.discr F b) := by
  have hv : Matrix.vecMul (⇑b) ((b.toMatrix c).map (algebraMap F E)) = ⇑c := by
    funext j
    simpa only [Matrix.vecMul, dotProduct, Matrix.map_apply, Module.Basis.toMatrix_apply,
      Algebra.smul_def, mul_comm] using b.sum_repr (c j)
  have hd := Algebra.discr_of_matrix_vecMul (⇑b) (b.toMatrix c)
  rw [hv] at hd
  have ho : ord F (b.toMatrix c).det = 0 := by
    refine le_antisymm ?_ (integral_change F E b c hb hc)
    calc
      _ = ord F (b.toMatrix c).det + 0 := (add_zero _).symm
      _ ≤ ord F (b.toMatrix c).det + ord F (c.toMatrix b).det :=
        add_le_add_right (integral_change F E c b hc hb) _
      _ = 0 := by rw [← ord_mul, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix,
        Module.Basis.toMatrix_self, Matrix.det_one, ord_one]
  rw [hd, ord_mul, ord_pow, ho, smul_zero, zero_add]

variable (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (m : ℕ) (hp : ¬ 3 ∣ m) (γ : E) (hγ : ord E γ = ((-(m:ℤ):ℤ):WithTop ℤ))

include hdeg hres hp hγ in
/-- L2796. This minimum formula includes zero coefficients. -/
theorem power_min (a : Fin 3 → F) :
    ord E (∑ i, a i • γ ^ i.val) =
    min (ord E (a 0 • γ^0)) (min (ord E (a 1 • γ^1)) (ord E (a 2 • γ^2))) := by
  let t (i : Fin 3) := a i • γ^i.val
  change ord E (∑ i, t i) = min (ord E (t 0)) (min (ord E (t 1)) (ord E (t 2)))
  apply le_antisymm
  · by_cases hz : (∑ i, t i) = 0
    · have hall (i : Fin 3) : t i = 0 := by
        by_contra h
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr h)
        have hm := StrictLayerTransfer.terms_mem F E hdeg hres m hp γ hγ a (n+1)
          (by change (∑ i, t i) ∈ _; simp [hz]) i
        change t i ∈ _ at hm
        rw [mem_lattice, ← hn, WithTop.coe_le_coe] at hm
        omega
      simp [hall]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr hz)
    have ht := StrictLayerTransfer.terms_mem F E hdeg hres m hp γ hγ a n ((mem_lattice E).mpr hn.le)
    rw [← hn, le_min_iff, le_min_iff]
    exact ⟨(mem_lattice E).mp (ht 0), (mem_lattice E).mp (ht 1), (mem_lattice E).mp (ht 2)⟩
  · rw [Fin.sum_univ_three, add_assoc]
    exact (min_le_min le_rfl (ord_add E _ _)).trans (ord_add E _ _)

include hdeg hres hp hγ in
/-- L2799, in terms of the valuations in the base field. -/
theorem power_min_base (a : Fin 3 → F) :
    ord E (∑ i, a i • γ ^ i.val) = min (3 • ord F (a 0))
      (min (3 • ord F (a 1) + ((-(m:ℤ):ℤ):WithTop ℤ))
        (3 • ord F (a 2) + ((-(2*(m:ℤ)):ℤ):WithTop ℤ))) := by
  rw [power_min F E hdeg hres m hp γ hγ]
  simp only [Algebra.smul_def, ord_mul, ord_algebraMap, ramification_three F E hdeg hres,
    ord_pow,hγ,zero_smul,one_smul,add_zero,← WithTop.coe_nsmul]
  simp

variable [Algebra.IsSeparable F E] (π : ringOfIntegers E)
  (hπ : (ValuativeRel.valuation E).IsUniformizer (π:E))

include hdeg hres hπ in
theorem field_discriminant (b : Module.Basis (Fin 3) F E)
    (hb : IntegralCoordinates F E b) :
    ord F (Algebra.discr F b) = ord E (aeval (π:E) (derivative (minpoly F (π:E)))) := by
  let p := CubicDiscriminantSquareClass.uniformizerPowerBasis F E hres π hπ
  let e := (finCongr (p.finrank.symm.trans hdeg)).trans Fin.revPerm
  let t := CubicIwahoriBasis.basis F E hdeg hres π hπ
  have ht : IntegralCoordinates F E t := by
    intro x
    rw [CubicIwahoriBasis.mem_lattice_iff F E hdeg hres π hπ]
    apply forall_congr'
    intro i
    rw [show (0+(i:ℤ))/3 = 0 by omega]
  rw [integral_discriminant F E t b ht hb]
  have heq : ⇑t = (⇑p.basis) ∘ e.symm := by
    funext i
    unfold t CubicIwahoriBasis.basis
    rw [Module.Basis.reindex_apply]
    rfl
  rw [heq]
  exact (congrArg (ord F) (Algebra.discr_reindex (A := F) (B := E) p.basis e)).trans
    (BoundaryIntegralBasis.power_basis_discriminant_order_local F E hres p (p.finrank.symm.trans hdeg))

include hdeg hres hγ hp in
set_option maxHeartbeats 1500000 in
/-- Lemma 14.1. The scaled integral power basis and the determinant of
the change from the unscaled power basis are exhibited, before the
comparison with the uniformizer discriminant. -/
theorem scaled_discriminant (ϖ : F) (hϖ : (ValuativeRel.valuation F).IsUniformizer ϖ) :
    ∃ b : Module.Basis (Fin 3) F E,
      (∀ i, b i = (ϖ^((i.val*m+2)/3)) • γ^i.val) ∧ IntegralCoordinates F E b ∧
      ord F (Algebra.discr F b) =
        (((2*((m:ℤ)+1):ℤ):WithTop ℤ) + ord E (aeval γ (derivative (minpoly F γ)))) := by
  let p := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral γ)
    (CubicMinimalGenerator.adjoin_eq_top F E hdeg hres m hp γ hγ)
  let e := finCongr (p.finrank.symm.trans hdeg)
  let a := p.basis.reindex e
  let n (i : Fin 3) := (i.val*m+2)/3
  let u (i : Fin 3) := Units.mk0 (ϖ^n i) (pow_ne_zero _ hϖ.ne_zero)
  let b := a.unitsSMul u
  have he (i : Fin 3) : b i = ϖ^n i • γ^i.val := by
    unfold b a
    rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  refine ⟨b,he,?_,?_⟩
  · have ht (i : Fin 3) : ord E (b i) = ((3*(n i:ℤ) - i.val*(m:ℤ) : ℤ) : WithTop ℤ) := by
      rw [he, Algebra.smul_def, ord_mul, ord_algebraMap, ramification_three F E hdeg hres,
        ord_pow, ord_uniformizer F hϖ, ord_pow, hγ, ← WithTop.coe_one, ← WithTop.coe_nsmul,
        ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe]
      simp; ring
    have ht' (i : Fin 3) : 0 ≤ 3*(n i:ℤ) - i.val*(m:ℤ) ∧ 3*(n i:ℤ) - i.val*(m:ℤ) < 3 := by
      rw [← Nat.cast_mul]; unfold n; omega
    intro x
    constructor
    · intro hx i
      let r (j : Fin 3) := b.repr x j * ϖ^n j
      have heq (j : Fin 3) : r j • γ^j.val = b.repr x j • b j := by
        rw [he, ← mul_smul]
      have hmem := StrictLayerTransfer.terms_mem F E hdeg hres m hp γ hγ r 0
        (by simp only [heq, b.sum_repr, hx]) i
      rw [heq,Algebra.smul_def,mem_lattice,ord_mul,ord_algebraMap,
        ramification_three F E hdeg hres,ht] at hmem
      by_cases hz : b.repr x i = 0
      · simp [hz]
      obtain ⟨l,hl⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hz)
      rw [← hl, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul] at hmem
      rw [mem_lattice, ← hl, WithTop.coe_le_coe]
      have := ht' i
      norm_num at hmem
      omega
    · intro hx
      rw [← b.sum_repr x]
      apply sum_mem
      intro i _
      have ha := hx i
      rw [Algebra.smul_def, mem_lattice, ord_mul, ord_algebraMap, ht]
      rw [mem_lattice, WithTop.coe_zero] at ha
      rw [WithTop.coe_zero]
      exact add_nonneg (nsmul_nonneg ha _) (WithTop.coe_nonneg.mpr (ht' i).1)
  · let M := Matrix.diagonal (fun i => ϖ^n i)
    have hM : Matrix.vecMul (⇑a) (M.map (algebraMap F E)) = ⇑b := by
      funext j
      simp [M, Matrix.vecMul, dotProduct, Matrix.diagonal]
      rw [Finset.sum_eq_single j]
      · simp [b, Module.Basis.unitsSMul_apply, Units.smul_def, u, Algebra.smul_def, mul_comm]
      · intro i hi hij
        simp [hij]
      · simp
    have hd := Algebra.discr_of_matrix_vecMul (⇑a) M
    rw [hM] at hd
    have hdet : ord F M.det = (((m:ℤ)+1):WithTop ℤ) := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simpa [n, BoundaryIntegralBasis.ceilThird, BoundaryIntegralBasis.ceilTwoThird] using
        BoundaryIntegralBasis.scaled_determinant_order F E ϖ hϖ m hp
    have hdisc : Algebra.discr F a = Algebra.discr F p.basis := by
      rw [show ⇑a = ⇑p.basis ∘ e.symm by funext i; exact Module.Basis.reindex_apply _ _ _]
      exact Algebra.discr_reindex (A := F) (B := E) p.basis e
    rw [hd, ord_mul, ord_pow, hdet, hdisc,
      BoundaryIntegralBasis.power_basis_discriminant_order_local F E hres p (p.finrank.symm.trans hdeg)]
    rfl

include hdeg hres hπ hp hγ in
theorem ord_derivative (d : ℤ)
    (hdiff : ord E (aeval (π:E) (derivative (minpoly F (π:E)))) = (d : WithTop ℤ)) :
    ord E (aeval γ (derivative (minpoly F γ))) = ((d-2-2*(m:ℤ):ℤ):WithTop ℤ) := by
  obtain ⟨v,hv⟩ := exists_ord_eq F 1
  obtain ⟨b,_,hb,hd⟩ := scaled_discriminant F E hdeg hres m hp γ hγ v
    ((ord_eq_one_iff_isUniformizer F v).mp hv)
  rw [← field_discriminant F E hdeg hres π hπ b hb, hd] at hdiff
  obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff E).mpr (CubicDifferent.field_minpoly_derivative_ne_zero F E γ))
  rw [← hq, ← WithTop.coe_add, WithTop.coe_eq_coe] at hdiff
  rw [← hq, WithTop.coe_eq_coe]
  omega

end Discriminant
end GL3LLC.ManuscriptMixed

namespace GL3LLC.ManuscriptMixed

open CubicParameter Polynomial

open CubicResidueData CubicTwistResidue

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (hp : ¬ 3 ∣ m) (w : ℕ) (hdiff : A.HasDifferent w)
  (hchar : residueCharacteristic F = 3)

include hp in
/-- L2813. A base-field root of the pure cubic would have valuation −m/3. -/
theorem pure_irreducible : Irreducible (X^3 - C A.N) := by
  have hd : (X^3 - C A.N).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd];decide) ?_
  intro z hz
  have hz' : z^3 = A.N := by simpa [Polynomial.IsRoot,sub_eq_zero] using hz
  have h : ord F A.N = ((-(m:ℤ):ℤ):WithTop ℤ) := A.norm_order
  rw [← hz'] at h
  have hn : z ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : (3:ℕ) ≠ 0),ord_zero] at h
    exact WithTop.coe_ne_top h.symm
  rw [ord_pow] at h
  obtain ⟨n,hn'⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hn)
  rw [← hn',← WithTop.coe_nsmul,WithTop.coe_eq_coe,nsmul_eq_mul] at h
  omega

variable [CharZero F]

include hp hdiff in
theorem derivative_order :
    ord A.E (3 * A.β ^ 2 - 2 * algebraMap F A.E A.tr * A.β +
      algebraMap F A.E A.second) = (((w:ℤ)-2*m : ℤ) : WithTop ℤ) := by
  rw [tr, ← A.derivative_eval hp]
  have h := ord_derivative F A.E A.degree A.res m hp A.β A.order A.pi
    A.uniformizer ((w:ℤ)+2) hdiff
  simpa only [add_sub_cancel_right] using h

include hp hdiff hchar in
/-- Proposition 14.2, L2801–2805. Apply the trace ideal formula to α
and α², then use the Newton identity and that two is a unit. -/
theorem trace_ideal_bounds :
    A.tr ∈ lattice F (((w:ℤ)+2-m)/3) ∧
    A.second ∈ lattice F (((w:ℤ)+2-2*m)/3) := by
  have htrace (x : A.E) (j : ℤ) (hx : x ∈ lattice A.E j) :
      Algebra.trace F A.E x ∈ lattice F (((w:ℤ)+2+j)/3) := by
    rw [add_comm]
    change _ ∈ (↑(lattice F _) : Set F)
    rw [← CubicTraceImage.trace_lattice_eq F A.E A.degree A.res A.pi A.uniformizer
      ((w:ℤ)+2) hdiff j]
    exact ⟨x,hx,rfl⟩
  have ht : A.tr ∈ lattice F (((w:ℤ)+2-m)/3) :=
    htrace A.β (-(m:ℤ)) ((mem_lattice A.E).mpr A.order.ge)
  have hq := htrace (A.β ^ 2) (- (2*(m:ℤ))) (by
    rw [mem_lattice,ord_pow,A.beta_order,← WithTop.coe_nsmul,WithTop.coe_le_coe,nsmul_eq_mul]
    omega)
  rw [A.trace_sq_second hp] at hq
  have hs := sub_mem_lattice F (lattice_antitone F
    (show ((w:ℤ)+2+ -(2*(m:ℤ)))/3 ≤ ((w:ℤ)+2-m)/3 + ((w:ℤ)+2-m)/3 by omega)
    (mul_mem_lattice F ht ht)) hq
  rw [← pow_two,sub_sub_cancel,mem_lattice,ord_mul] at hs
  have h2 : ord F (2:F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num) (by rw [hchar];norm_num)
  rw [h2,zero_add] at hs
  exact ⟨ht,(mem_lattice F).mpr hs⟩

include hp hdiff hchar in
theorem lower_bounds :
    algebraMap F A.E A.tr ∈ lattice A.E ((w:ℤ)-m) ∧
    algebraMap F A.E A.second ∈ lattice A.E ((w:ℤ)-2*m) := by
  have h (x : F) (j : ℤ) (hx : x ∈ lattice F ((j+2)/3)) :
      algebraMap F A.E x ∈ lattice A.E j := by
    rw [mem_lattice,ord_algebraMap,ramification_three F A.E A.degree A.res]
    have hh := nsmul_le_nsmul_right ((mem_lattice F).mp hx) 3
    rw [← WithTop.coe_nsmul,nsmul_eq_mul] at hh
    apply le_trans _ hh
    rw [WithTop.coe_le_coe]; omega
  obtain ⟨ht,hs⟩ := trace_ideal_bounds A hp w hdiff hchar
  exact ⟨h _ _ (by rw [show (w:ℤ)-m+2 = w+2-m by omega]; exact ht),
    h _ _ (by rw [show (w:ℤ)-2*m+2 = w+2-2*m by omega]; exact hs)⟩

include hp hdiff hchar in
theorem trace_bound (hboundary : m ≤ 2*w) :
    algebraMap F A.E A.tr ∈ lattice A.E (adaptedDepth m) := by
  have hb := (lower_bounds A hp w hdiff hchar).1
  by_cases h : A.tr = 0
  · simp [h]
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr h)
  rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res, ← hz,
    ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hb ⊢
  unfold adaptedDepth
  omega

variable (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ))

include he hdiff hp hchar in
theorem second_exact (hm : m = 2*w) :
    ord F A.second = ((-(w:ℤ) : ℤ) : WithTop ℤ) := by
  have ht := trace_bound A hp w hdiff hchar hm.le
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
  have hs := (lower_bounds A hp w hdiff hchar).2
  have hd := derivative_order A hp w hdiff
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
      (second_exact A hp w hdiff hchar e he heq)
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
      (lower_bounds A hp w hdiff hchar).2

include hp hϖ in
/-- Proposition 14.2, L2833. The Bézout exponents can both be chosen
positive. The resulting uniformizer has a pure cubic minimal polynomial. -/
theorem pure_uniformizer (N : F) (hrel : A.β ^ 3 = algebraMap F A.E N) :
    ∃ (a b : ℕ) (q : ringOfIntegers A.E),
      -(m:ℤ)*a + 3*b = 1 ∧ (q:A.E) = A.β^a * algebraMap F A.E ((ϖ:F)^b) ∧
      (ValuativeRel.valuation A.E).IsUniformizer (q:A.E) ∧
      minpoly F (q:A.E) = X^3 - C (N^a * ((ϖ:F)^b)^3) := by
  obtain ⟨a,b,hab⟩ : ∃ a b : ℕ, -(m:ℤ)*a + 3*b = 1 := by
    by_cases h : m%3 = 1
    · exact ⟨2, (2*m+1)/3, by omega⟩
    · exact ⟨1, (m+1)/3, by omega⟩
  let y := A.β^a * algebraMap F A.E ((ϖ:F)^b)
  have hy : ord A.E y = 1 := by
    unfold y
    rw [ord_mul, ord_pow, A.beta_order, ord_algebraMap, ramification_three F A.E A.degree A.res,
      ord_pow, ord_uniformizer F hϖ, ← WithTop.coe_one, ← WithTop.coe_nsmul,
      ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,WithTop.coe_eq_coe]
    simpa [nsmul_eq_mul, mul_comm (a:ℤ)] using hab
  let q : ringOfIntegers A.E := ⟨y,(ord_nonneg_iff_mem_integer A.E y).mp (by rw [hy];simp)⟩
  have hq : (ValuativeRel.valuation A.E).IsUniformizer (q:A.E) :=
    (ord_eq_one_iff_isUniformizer A.E _).mp hy
  refine ⟨a,b,q,hab,rfl,hq,?_⟩
  have hc : (q:A.E)^3 = algebraMap F A.E (N^a * ((ϖ:F)^b)^3) := by
    change (A.β^a * algebraMap F A.E ((ϖ:F)^b))^3 = _
    rw [mul_pow, ← pow_mul, mul_comm a 3, pow_mul, hrel, map_mul, map_pow, map_pow, map_pow, map_pow]
  have hg := CubicDifferent.field_adjoin_eq_top_of_integer_adjoin_eq_top F A.E q
    (algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one F A.E A.res q hq)
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral (q:A.E)))
    ?_ (minpoly.dvd F (q:A.E) ?_) ?_
  · exact monic_X_pow_sub_C _ (by decide)
  · simp only [map_sub,map_pow,aeval_X,aeval_C,hc,sub_self]
  · rw [CubicDifferent.minpoly_natDegree_eq_three F A.E (q:A.E) hg A.degree]
    compute_degree!

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

include hp hchar he hϖ hψ in
theorem pure_different (N : F) (hrel : A.β^3 = algebraMap F A.E N) :
    ∃ u, A.HasDifferent u ∧ (u:ℤ) = 3*e := by
  obtain ⟨a,b,q,_,_,hq,hpoly⟩ := pure_uniformizer A hp ϖ hϖ N hrel
  obtain ⟨u,_,hd⟩ := CubicWildDifferent.exists_w F A.E A.degree A.res hchar A.pi A.uniformizer
  have hv := A.different_at ψ hψ hchar q hq u hd
  have hdq : aeval (q:A.E) (derivative (minpoly F (q:A.E))) = 3 * (q:A.E)^2 := by
    rw [hpoly, derivative_sub, derivative_C, sub_zero]
    norm_num [derivative_X_pow,map_ofNat]
  rw [hdq, ord_mul, ← map_ofNat (algebraMap F A.E) 3, ord_algebraMap, he,
    ramification_three F A.E A.degree A.res, ord_pow, ord_uniformizer A.E hq,
    ← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add] at hv
  change (((3:ℕ) • e + (2:ℕ) • (1:ℤ):ℤ):WithTop ℤ) = (((u:ℤ)+2:ℤ):WithTop ℤ) at hv
  rw [WithTop.coe_eq_coe,nsmul_eq_mul,nsmul_eq_mul] at hv
  exact ⟨u,hd,by omega⟩

include hp hchar he hϖ hψ in
/-- For a nonzero retained digit, compare the two derivative terms
and use Lemma 14.1. In the pure case compute at the new uniformizer. -/
theorem depressed_different (N s : F)
    (hrel : A.β^3 + algebraMap F A.E s * A.β = algebraMap F A.E N)
    (hsmall : (m:ℤ) < 6*e) :
    (s = 0 → ∃ u, A.HasDifferent u ∧ (u:ℤ) = 3*e) ∧
    (∀ h : ℕ, m = 2*h → ord F s = ((-(h:ℤ):ℤ) : WithTop ℤ) → A.HasDifferent h) := by
  constructor
  · intro hs
    rw [hs,map_zero,zero_mul,add_zero] at hrel
    exact pure_different A hp hchar e he ϖ hϖ ψ hψ N hrel
  obtain ⟨v, _, hd⟩ := CubicWildDifferent.exists_w F A.E A.degree A.res hchar A.pi A.uniformizer
  have hv := ord_derivative F A.E A.degree A.res m hp A.β A.order A.pi A.uniformizer
    ((v:ℤ)+2) hd
  rw [A.depressed_derivative_eval hp N s hrel,add_sub_cancel_right] at hv
  · intro h hm hs
    have ho : ord A.E (algebraMap F A.E s) = ((3 * -(h:ℤ):ℤ):WithTop ℤ) := by
      rw [ord_algebraMap, ramification_three F A.E A.degree A.res, hs, ← WithTop.coe_nsmul,
        nsmul_eq_mul]
      norm_num
    have hlt : ord A.E (algebraMap F A.E s) < ord A.E (3*A.β^2) := by
      rw [ho, A.three_beta_sq e he, WithTop.coe_lt_coe]; omega
    rw [ord_add_eq_min A.E hlt.ne', min_eq_right hlt.le, ho, WithTop.coe_eq_coe] at hv
    exact (show v = h by omega) ▸ (show A.HasDifferent v from hd)

end GL3LLC.ManuscriptMixed

namespace GL3LLC.ManuscriptMixed

open CubicParameter

open GodementJacquet Section17IwahoriPowers CubicIwahoriBasis

variable {F : Type} [Field F]

private theorem companion_cubic {V : Type} [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 3) F V) (L : Module.End F V) (s₀ N : F)
    (h0 : L (b 0) = b 1) (h1 : L (b 1) = b 2)
    (h2 : L (b 2) = N • b 0 - s₀ • b 1) :
    L^3 + algebraMap F (Module.End F V) s₀ * L = algebraMap F (Module.End F V) N := by
  rw [show L^3 = L * (L*L) by rw [pow_succ', pow_two]]
  apply b.ext
  intro i
  change L (L (L (b i))) + s₀ • L (b i) = N • b i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> simp only [h0, h1, h2, map_sub, map_smul, sub_add_cancel]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} (A : CubicParameter F m) (hp : ¬ 3 ∣ m)

private theorem matrix_depth (L : Module.End F A.E) (r : ℤ)
    (hL : ∀ d : ℤ, ∀ x ∈ lattice A.E d, L x ∈ lattice A.E (r+d)) :
    InIwahoriPower F r
      (LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer) L) := by
  intro i j
  let b := basis F A.E A.degree A.res A.pi A.uniformizer
  have hj : b j ∈ lattice A.E (2 - (j.val : ℤ)) :=
    (mem_lattice A.E).mpr (ord_basis F A.E A.degree A.res A.pi A.uniformizer j).ge
  have h := (mem_lattice_iff F A.E A.degree A.res A.pi A.uniformizer _ _).mp
    (hL _ _ hj) i
  rw [LinearMap.toMatrixAlgEquiv_apply, show entryDepth r i j =
    (r + (2 - (j.val : ℤ)) + i.val) / 3 by unfold entryDepth; omega]
  exact h

include hp in
private theorem parameter_basis :
    ∃ b : Module.Basis (Fin 3) F A.E, ∀ i, b i = A.β ^ i.val := by
  let p := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral A.β)
    (CubicMinimalGenerator.adjoin_eq_top F A.E A.degree A.res m hp A.β A.order)
  refine ⟨p.basis.reindex (finCongr (p.finrank.symm.trans A.degree)), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

include hp in
/-- Replacing the last column by the coefficients of a depressed cubic
changes the multiplication matrix only in the prescribed Iwahori layer. -/
theorem companion_trace (s t : F)
    (hrel : A.β^3 + algebraMap F A.E s * A.β - algebraMap F A.E t * A.β^2 =
      algebraMap F A.E (Algebra.norm F A.β))
    (s₀ : F) (r : ℤ) (ht : algebraMap F A.E t ∈ lattice A.E r)
    (hsd : algebraMap F A.E (s-s₀) ∈ lattice A.E (r-m)) :
    ∃ B : Mat F, InIwahoriPower F r (B - A.matrix) ∧
      B^3 + algebraMap F (Mat F) s₀ * B = algebraMap F (Mat F) (Algebra.norm F A.β) ∧
      (A.matrix * B).trace = -s-s₀ := by
  obtain ⟨b, hb⟩ := parameter_basis A hp
  let c := algebraMap F A.E (s-s₀) / A.β - algebraMap F A.E t
  have hc : c ∈ lattice A.E r := by
    apply sub_mem_lattice A.E _ ht
    rw [div_mem_lattice_iff A.E _ _ (-(m : ℤ)) r A.order, neg_add_eq_sub]
    exact hsd
  let C := (b.coord 2).smulRight (A.β^2 * c)
  let L : Module.End F A.E := Algebra.lmul F A.E A.β + C
  let T := LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer)
  have hL (i : Fin 3) : L (b i) = A.β * b i + (b.repr (b i) 2) • (A.β^2 * c) := rfl
  have h0 : L (b 0) = b 1 := by
    rw [hL, Module.Basis.repr_self]
    simp [hb]
  have h1 : L (b 1) = b 2 := by
    rw [hL, Module.Basis.repr_self]
    simp [hb, pow_two]
  have h2 : L (b 2) = (Algebra.norm F A.β) • b 0 - s₀ • b 1 := by
    have hβ : A.β ≠ 0 := (ord_ne_top_iff A.E).mp (by rw [A.order]; exact WithTop.coe_ne_top)
    rw [hL, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul, hb, hb, hb,
      Algebra.smul_def, Algebra.smul_def, ← hrel]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, c, map_sub]
    field_simp
    ring
  refine ⟨T L, ?_, ?_, ?_⟩
  · change InIwahoriPower F r (T (Algebra.lmul F A.E A.β + C) - T (Algebra.lmul F A.E A.β))
    rw [map_add, add_sub_cancel_left]
    apply matrix_depth A
    intro d x hx
    have hsum : (∑ i : Fin 3, b.repr x i • A.β ^ i.val) = x := by
      simpa only [hb] using b.sum_repr x
    have hlast : b.repr x 2 • A.β^2 ∈ lattice A.E d :=
      StrictLayerTransfer.terms_mem F A.E A.degree A.res m hp A.β A.order
        (fun i => b.repr x i) d (hsum.symm ▸ hx) 2
    change b.repr x 2 • (A.β^2 * c) ∈ lattice A.E (r+d)
    rw [← smul_mul_assoc, mul_comm]
    exact mul_mem_lattice A.E hc hlast
  · have he := congrArg T (companion_cubic b L s₀ (Algebra.norm F A.β) h0 h1 h2)
    rwa [map_add, map_pow, map_mul, AlgEquiv.commutes, AlgEquiv.commutes] at he
  · let P := Algebra.lmul F A.E A.β
    have hP0 : P (b 0) = b 1 := by simp [P,hb]
    have hP1 : P (b 1) = b 2 := by simp [P,hb,pow_two]
    have hP2 : P (b 2) =
        (Algebra.norm F A.β) • b 0 - s • b 1 + t • b 2 := by
      change A.β * b 2 = _
      rw [hb,hb,hb, Algebra.smul_def, Algebra.smul_def,Algebra.smul_def, ← hrel]
      simp only [Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one]
      ring
    change (T P * T L).trace = _
    rw [← map_mul]
    change (LinearMap.toMatrix _ _ (P * L)).trace = _
    rw [← LinearMap.trace_eq_matrix_trace,LinearMap.trace_eq_matrix_trace F b,Matrix.trace,
      Fin.sum_univ_three]
    simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,Module.End.mul_apply,h0,h1,h2,
      hP2,map_sub,map_smul,hP0,hP1,map_add,Finsupp.add_apply,Finsupp.sub_apply,
      Finsupp.smul_apply,Module.Basis.repr_self]
    simp
    ring

end GL3LLC.ManuscriptMixed

namespace GL3LLC.ManuscriptMixed

open CubicParameter
open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers Section17IwahoriTrace
open CubicResidueData

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)

include hm hp in
private theorem adapted_half_value (had : D.IsAdapted ψ)
    (u : D.Eˣ) (hu : u ∈ unitFiltration D.E h) (hu' : u ∈ unitFiltration D.E 1) :
    D.PrincipalValue u hu' =
      ψ.character (Algebra.trace F D.E (D.β * ((u:D.E) - 1))) := by
  have hh : 0 < h := by omega
  have huH := AutomorphicCubic.principal_mem_simple F D.E D.degree D.res D.pi D.uniformizer m u hu'
  have huU := (IwahoriPlaneField.embUnit_mem_U_iff F D.E D.degree D.res D.pi D.uniformizer h hh u).mpr hu
  have hv := had.2 h hh hm _ huH huU
  refine hv.trans ?_
  rw [← trace_emb F D.E D.degree D.res D.pi D.uniformizer, map_mul, map_sub, map_one]
  rfl

variable [CharZero F] (hchar : residueCharacteristic F = 3)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ))
  (hd : A.HasDifferent h) (had : A.IsAdapted ψ)
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))

include hm hp had hϖ in
/-- L2821–2825. The two characters evaluated on 1+zϖʰβ₀. -/
theorem jump_values (g : Group3 F) (hAD : A.SameAt D g)
    (hD : D.Depressed A.N 0) (hmix : (A.matrix * D.embedAt g D.β).trace = -A.second)
    (z : ringOfIntegers F) :
    ∃ (u : D.Eˣ) (_ : u ∈ unitFiltration D.E h) (hu' : u ∈ unitFiltration D.E 1),
      (u:D.E) = 1 + ((z:F)*(ϖ:F)^h) • D.β ∧
      D.PrincipalValue u hu' = ψ.character (-(z:F)*(ϖ:F)^h*A.second) ∧
      ψ.character (Algebra.trace F D.E (D.β * ((u:D.E) - 1))) = 1 := by
  have hh : 0 < h := by omega
  let y : F := (z:F) * (ϖ:F)^h
  have hy : y ∈ lattice F (h:ℤ) := by
    rw [mem_lattice,show y = (z:F)*(ϖ:F)^h from rfl,ord_mul,ord_pow,ord_uniformizer F hϖ]
    simpa using le_add_of_nonneg_left ((ord_nonneg_iff_mem_integer F (z:F)).mpr z.property)
      (a := h • (1 : WithTop ℤ))
  have hy' : algebraMap F D.E y ∈ lattice D.E (3*(h:ℤ)) := by
    rw [mem_lattice, ord_algebraMap, ramification_three F D.E D.degree D.res]
    have h3 := nsmul_le_nsmul_right ((mem_lattice F).mp hy) 3
    simpa only [← WithTop.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat] using h3
  have hx : y • D.β ∈ lattice D.E (h:ℤ) := by
    rw [Algebra.smul_def]
    exact lattice_antitone D.E (by omega) (mul_mem_lattice D.E hy'
      ((mem_lattice D.E).mpr D.beta_order.ge))
  let u := positiveUnitOfLattice D.E hh ⟨_,hx⟩
  have hu' := unitFiltration_antitone D.E hh u.property
  have hu : (u.val:D.E) = 1 + y • D.β := coe_positiveUnitOfLattice D.E hh _
  refine ⟨_,u.property,hu',hu,?_,?_⟩
  · rw [A.boundary_theta D ψ h hh hm g hAD had _ u.property hu',
      hu,add_sub_cancel_left,map_smul,Matrix.mul_smul,Matrix.trace_smul,hmix,smul_eq_mul]
    simp [y]
  · rw [hu, add_sub_cancel_left, mul_smul_comm, ← pow_two, map_smul,
      D.depressed_trace_sq hp A.N 0 hD,mul_zero,smul_zero]
    simp

include hm hp hψ had hd hchar he hϖ in
/-- L2813–2826. This particular pure companion has the same simple
character and an exact mixed trace. Varying z through the integers
detects its failure to be adapted at equality. -/
theorem pure_companion_obstruction :
    ∃ (D : CubicParameter F m) (g : Group3 F),
      A.SameAt D g ∧ D.IsSimple ψ ∧ D.Depressed A.N 0 ∧
      InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix) ∧
      (A.matrix * D.embedAt g D.β).trace = -A.second ∧
      (∃ z : ringOfIntegers F, ψ.character (-(z:F)*(ϖ:F)^h*A.second) ≠ 1) ∧
      ¬ D.IsAdapted ψ := by
  obtain ⟨ht,hs⟩ := lower_bounds A hp h hd hchar
  obtain ⟨X,hX,hpoly,hmix⟩ := companion_trace A hp A.second A.tr (A.cubic_relation hp)
    0 (-(h:ℤ)) (lattice_antitone A.E (by omega) ht)
    (by rw [sub_zero]; exact lattice_antitone A.E (by omega) hs)
  obtain ⟨D,g,hAD,hsD,_,hDX⟩ :=
    ClassicalAdjustment.vary A ψ hψ hchar hp (A.minimal hp) had.1 h hd h (by omega) _ hX
  rw [add_sub_cancel] at hDX
  have hD := D.depressed_of_matrix g X hDX A.N 0 hpoly
  rw [← hDX] at hX hmix
  rw [sub_zero] at hmix
  have hne : ∃ z : ringOfIntegers F, ψ.character (-(z:F)*(ϖ:F)^h*A.second) ≠ 1 := by
    by_contra! hall
    have hu : ord F ((ϖ:F)^h*A.second) = 0 := by
      rw [ord_mul, ord_pow, ord_uniformizer F hϖ, second_exact A hp h hd hchar e he hm]
      simp
    have hu' : (ϖ:F)^h*A.second ≠ 0 := (ord_ne_top_iff F).mp (by rw [hu];simp)
    have hv : AddCharTrivialOnLattice F ψ.character 0 := by
      intro x hx
      have hz : -x / ((ϖ:F)^h*A.second) ∈ lattice F 0 := by
        rw [div_mem_lattice_iff F _ _ 0 0 hu,add_zero]
        exact neg_mem hx
      have hz' := hall ⟨_,(mem_lattice_zero_iff F).mp hz⟩
      change ψ.character (-(-x / ((ϖ:F)^h*A.second)) * (ϖ:F)^h*A.second) = 1 at hz'
      rw [neg_div,neg_neg,mul_assoc,div_mul_cancel₀ _ hu'] at hz'
      exact hz'
    have := (ψ.trivialOnLattice_iff _).mp hv
    omega
  refine ⟨D,g,hAD,hsD,hD,hX,hmix,hne,?_⟩
  intro had'
  obtain ⟨z,hz⟩ := hne
  obtain ⟨u,hu,hu',_,htheta,htr⟩ :=
    jump_values A D ψ h hm hp had ϖ hϖ g hAD hD hmix z
  exact hz (htheta.symm.trans ((adapted_half_value D ψ h hm hp had' u hu hu').trans htr))

end GL3LLC.ManuscriptMixed

namespace GL3LLC.ManuscriptMixed

open CubicParameter

open GodementJacquet AutomorphicCubic CubicResidueData Section17IwahoriPowers
open CompactLineCriterion Section17Supercuspidal

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
  {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
  (w : ℕ) (hdiff : A.HasDifferent w) (hb : m ≤ 2*w)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (ha : A.IsAdapted ψ)

include hψ hchar hp hdiff hb he hϖ ha in
/-- L2813–2826. The first companion works at the level of the simple
character throughout the range. The equality case also comes with
the explicit obstruction at the middle layer. -/
theorem pure_trial :
    Irreducible (Polynomial.X^3 - Polynomial.C A.N) ∧
      ∃ (D : CubicParameter F m) (g : Group3 F),
        A.SameAt D g ∧ D.IsSimple ψ ∧ D.Depressed A.N 0 ∧
        InIwahoriPower F ((w:ℤ)-m) (D.embedAt g D.β - A.matrix) ∧
        (A.matrix * D.embedAt g D.β).trace = -A.second ∧
        (m = 2*w → ¬ D.IsAdapted ψ) := by
  refine ⟨pure_irreducible A hp,?_⟩
  rcases hb.eq_or_lt with heq | hlt
  · obtain ⟨D,g,hAD,hs,hD,hX,hmix,_,hbad⟩ :=
      pure_companion_obstruction A ψ hψ w heq hp hchar e he hdiff ha ϖ hϖ
    rw [show (w:ℤ)-m = -(w:ℤ) by omega]
    exact ⟨D,g,hAD,hs,hD,hX,hmix,fun _ => hbad⟩
  · obtain ⟨ht,hs⟩ := lower_bounds A hp w hdiff hchar
    obtain ⟨X,hX,hpoly,hmix⟩ := companion_trace A hp A.second A.tr (A.cubic_relation hp)
      0 ((w:ℤ)-m) ht (by rw [sub_zero,show (w:ℤ)-m-m = w-2*m by omega];exact hs)
    have hclose : InIwahoriPower F (-((m/2:ℕ):ℤ)) (X - A.matrix) := by
      intro i j
      exact lattice_antitone F (by unfold entryDepth;omega) (hX i j)
    obtain ⟨D,g,hAD,hsD,_,hDX⟩ :=
      ClassicalAdjustment.vary A ψ hψ hchar hp (A.minimal hp) ha.1 w hdiff (m/2) le_rfl _ hclose
    rw [add_sub_cancel] at hDX
    have hD := D.depressed_of_matrix g X hDX A.N 0 hpoly
    rw [← hDX] at hX hmix
    rw [sub_zero] at hmix
    exact ⟨D,g,hAD,hsD,hD,hX,hmix,fun heq => (hlt.ne heq).elim⟩

include hψ hchar hp hdiff hb he hϖ ha in
theorem trace_zero_parameter :
    ∃ (D : CubicParameter F m) (g : Group3 F) (s : F),
      A.SameAt D g ∧ D.IsAdapted ψ ∧ D.Depressed A.N s ∧
      InIwahoriPower F (adaptedDepth m) (D.embedAt g D.β - A.matrix) ∧
      ((s = 0 ∧ m < 2*w) ∨ (m = 2*w ∧ ord F s = ((-(w:ℤ):ℤ):WithTop ℤ) ∧
        ∃ z : ResidueField F, z ≠ 0 ∧ s = liftSecond w ϖ z)) := by
  obtain ⟨s, hs, hcases⟩ := choose_second A hp w hdiff hchar e he ϖ hϖ hb
  obtain ⟨B, hclose, hB,_⟩ := companion_trace A hp A.second A.tr (A.cubic_relation hp)
    s (adaptedDepth m) (trace_bound A hp w hdiff hchar hb) hs
  obtain ⟨D, g, hAD, had, heq⟩ := A.adapted_perturb ψ hψ hchar hp ha w hdiff B hclose
  exact ⟨D, g, s, hAD, had, D.depressed_of_matrix g B heq A.N s hB, by rwa [heq], hcases⟩

include hψ hchar hp hdiff hb he hϖ ha in
set_option maxHeartbeats 1300000 in
/-- Proposition mixed-depressed, with the new adapted model still realizing ρ.
In the second branch the middle coefficient retains its Teichmüller representative. -/
theorem mixed_depressed (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
    (ho : Occurs ρ A.H A.θ) :
    ord F A.N = ((-(m:ℤ)):WithTop ℤ) ∧ (m:ℤ) < 6*e ∧
      ∃ (D : CubicParameter F m) (g : Group3 F) (s : F) (ν : LocalQuasiCharData D.E),
        A.SameAt D g ∧ D.IsAdapted ψ ∧ Occurs ρ D.H D.θ ∧ D.Model ψ ρ ν.character ∧
        D.Depressed A.N s ∧ Algebra.trace F D.E D.β = 0 ∧
        (∀ c : F, Algebra.norm F (D.β + algebraMap F D.E c) = A.N + s*c + c^3) ∧
        InIwahoriPower F (adaptedDepth m) (D.embedAt g D.β - A.matrix) ∧
        ((s = 0 ∧ m < 2*w ∧ (∃ u : ℕ, D.HasDifferent u ∧ (u:ℤ) = 3*e) ∧
            ν.conductor - 1 ≤ (m-1)/2) ∨
          (m = 2*w ∧ ord F s = ((-(w:ℤ)):WithTop ℤ) ∧
            (∃ z : ResidueField F, z ≠ 0 ∧ s = liftSecond w ϖ z) ∧
            D.HasDifferent w ∧ ν.conductor - 1 = w)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (h.symm ▸ dvd_zero _)
  have hsmall := A.small_level hp w hdiff hchar e he hb
  obtain ⟨D, g, s, hAD, had, heq, hclose, hs⟩ :=
    trace_zero_parameter A ψ hψ hchar hp w hdiff hb e he ϖ hϖ ha
  have hoD := A.occurs_of_same D ρ ⟨g,hAD⟩ ho
  obtain ⟨ξ, hξ, _⟩ := unique_field_character F D.E D.degree D.res D.pi D.uniformizer
    m hm hp ψ hψ hchar D.β D.order D.θ had ρ hρ hoD
  have hDiff := depressed_different D hp hchar e he ϖ hϖ ψ hψ A.N s heq hsmall
  have htr := D.depressed_trace hp A.N s heq
  have hnorm := D.depressed_norm hp A.N s heq
  refine ⟨A.norm_order, hsmall, D, g, s, ?_⟩
  rcases hs with ⟨hs,hlt⟩ | ⟨hEq,hord,hz⟩
  · obtain ⟨u, hu, hu'⟩ := hDiff.1 hs
    have hmu : m < 2*u := by omega
    have htriv := (D.depressed_conductor ψ hψ hm had u hu ξ hξ.1).1 hmu
    obtain ⟨ν, hν, _⟩ := bundle_conductor ξ _ htriv
    have hsw := ((D.depressed_swan ψ hψ hm had u hu ξ hξ.1 ν hν).1 hmu).2
    exact ⟨ν,hAD,had,hoD,by rw [hν]; exact hξ,heq,htr,hnorm,hclose,
      Or.inl ⟨hs,hlt,⟨u,hu,hu'⟩,hsw⟩⟩
  · have hd := hDiff.2 w hEq hord
    have hcond := (D.depressed_conductor ψ hψ hm had w hd ξ hξ.1).2 hEq
    exact ⟨⟨ξ,w+1,hcond⟩,hAD,had,hoD,hξ,heq,htr,hnorm,hclose,
      Or.inr ⟨hEq,hord,hz,hd,rfl⟩⟩

end GL3LLC.ManuscriptMixed

namespace GL3LLC.ManuscriptMixed.Quartic

open BoundaryConstruction BoundaryQuarticFrobenius Polynomial
noncomputable section

variable {k : Type*} [Field k] (c d : k) [CharP k 3] (hd : d ≠ 0)

/-- Proposition 15.3, L3330. Compute the discriminant via the resultant
with the derivative X³. -/
theorem discriminant : (boundaryQuartic c d).discr = d^6 := by
  have hh := resultant_deriv (f := boundaryQuartic c d)
    (natDegree_pos_iff_degree_pos.mp (by rw [degree_four]; decide))
  rw [boundaryQuartic_derivative_char_three, degree_four, (monic c d).leadingCoeff,
    show (4:ℕ)-1=3 from rfl, resultant_X_pow_right _ 4 3 (degree_four c d).le,
    Polynomial.coeff_zero_eq_eval_zero] at hh
  norm_num [boundaryQuartic, ← pow_mul] at hh
  simpa [boundaryQuartic] using hh.symm

local notation "K" => AlgebraicClosure k
local notation "ι" => algebraMap k (AlgebraicClosure k)
local notation "R" => Polynomial.rootSet (boundaryQuartic c d) (AlgebraicClosure k)

include hd in
private theorem root_finset :
    ∃ s : Finset K, s.card = 4 ∧ (∀ x, x ∈ s ↔ x ∈ R) ∧
      (boundaryQuartic c d).map ι = ∏ x ∈ s, (X - C x) := by
  classical
  let P := (boundaryQuartic c d).map ι
  have hsplit := IsAlgClosed.splits P
  have hnd : P.roots.Nodup := nodup_roots (separable c d hd).map
  refine ⟨P.roots.toFinset, ?_, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup hnd, ← hsplit.natDegree_eq_card_roots,
      natDegree_map, degree_four]
  · intro x
    rw [Multiset.mem_toFinset]
    exact mem_aroots.trans mem_rootSet.symm
  · change P = (Multiset.map (fun x => X - C x) P.roots.toFinset.val).prod
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    exact hsplit.eq_prod_roots_of_monic ((monic c d).map _)

omit [CharP k 3] in
private theorem mem_iff (x : K) : x ∈ R ↔ x^4 - ι c * x^3 + (ι d)^2 = 0 := by
  rw [mem_rootSet_of_ne (monic c d).ne_zero]
  simp [boundaryQuartic]

variable [Fintype k]
local notation "σ" => FiniteField.frobeniusAlgHom k (AlgebraicClosure k)

omit [CharP k 3] in
private theorem fixed (x : K) (hx : σ x = x) : ∃ a : k, ι a = x := by
  let f : k[X] := X ^ Fintype.card k - X
  have hs : f.Splits := by
    rw [splits_iff_card_roots]
    unfold f
    rw [FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]
    simp
  have hr : x ∈ (f.map ι).roots := by
    rw [mem_roots_map (FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card)]
    simpa using sub_eq_zero.mpr (show x ^ Fintype.card k = x from hx)
  rw [hs.roots_map] at hr
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hr
  exact ⟨a, ha⟩

omit [CharP k 3] in
private theorem frob_mem (x : K) (hx : x ∈ R) : σ x ∈ R := by
  rw [mem_rootSet_of_ne (monic c d).ne_zero] at hx ⊢
  rw [aeval_algHom_apply, hx, map_zero]

variable (hno : ∀ t : k, t^4 - c*t^3 + d^2 ≠ 0)

omit [CharP k 3] in
include hno in
private theorem not_fixed (x : K) (hx : x ∈ R) : σ x ≠ x := by
  intro he
  obtain ⟨a, rfl⟩ := fixed _ he
  apply hno a
  apply (algebraMap k K).injective
  rw [map_add, map_sub, map_mul, map_pow, map_pow, map_pow, map_zero]
  exact (mem_iff _ _ _).mp hx

omit [Fintype k] in
include hd in
private theorem four_factor (x y z w : K)
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    (boundaryQuartic c d).map ι = (X - C x) * (X - C y) * ((X - C z) * (X - C w)) ∧
    ∀ v ∈ R, v = x ∨ v = y ∨ v = z ∨ v = w := by
  classical
  obtain ⟨s, hs, hmem, hprod⟩ := root_finset c d hd
  have he : ({x,y,z,w} : Finset K) = s := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hmem, hx, hy, hz, hw]
    · simp [hs, hxy, hxz, hxw, hyz, hyw, hzw]
  subst s
  constructor
  · rw [hprod]
    simp [hxy, hxz, hxw, hyz, hyw, hzw, mul_assoc]
  · intro v hv
    simpa using (hmem v).mpr hv

omit [Fintype k] in
include hd in
/-- The Vandermonde determinant is the alternating square root of the
discriminant for any numbering of the four roots. -/
theorem vandermonde_sq (v : Fin 4 → K) (hv : ∀ i, v i ∈ R)
    (hinj : Function.Injective v) :
    (Matrix.vandermonde v).det ^ 2 = ι ((boundaryQuartic c d).discr) := by
  have hprod := (four_factor c d hd (v 0) (v 1) (v 2) (v 3)
    (hv _) (hv _) (hv _) (hv _) (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))).1
  have hp : v 0 * v 1 * (v 2 * v 3) = (ι d)^2 := by
    have h := congrArg (eval 0) hprod
    simpa [boundaryQuartic] using h.symm
  have hd' := congrArg derivative hprod
  rw [derivative_map, boundaryQuartic_derivative_char_three] at hd'
  have hv' := Matrix.det_vandermonde v
  rw [Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1,2,3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2,3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ by decide] at hv'
  simp at hv'
  have h0 := congrArg (eval (v 0)) hd'
  simp [derivative_mul] at h0
  have h1 := congrArg (eval (v 1)) hd'
  simp [derivative_mul] at h1
  have h2 := congrArg (eval (v 2)) hd'
  simp [derivative_mul] at h2
  have h3 := congrArg (eval (v 3)) hd'
  simp [derivative_mul] at h3
  rw [hv',discriminant,map_pow, show (ι d)^6 = ((ι d)^2)^3 by ring, ← hp, mul_pow _ _ 3, mul_pow _ _ 3, mul_pow _ _ 3]
  rw [h0, h1, h2, h3,
    ← neg_sub (v 1) (v 0), ← neg_sub (v 2) (v 0), ← neg_sub (v 3) (v 0),
    ← neg_sub (v 2) (v 1), ← neg_sub (v 3) (v 1), ← neg_sub (v 3) (v 2)]
  simp only [pow_two, neg_mul, mul_neg, neg_neg]
  simp only [mul_comm, mul_left_comm, mul_assoc]

include hd in
/-- The discriminant is a nonzero square. Its alternating square root
is fixed by Frobenius, so the associated permutation has sign +1. -/
theorem frobenius_even (v : Fin 4 → K) (hv : ∀ i, v i ∈ R)
    (hinj : Function.Injective v) (p : Equiv.Perm (Fin 4))
    (hp : ∀ i, v (p i) = σ (v i)) : Equiv.Perm.sign p = 1 := by
  let Δ := (Matrix.vandermonde v).det
  have hsq : Δ^2 = (ι (d^3))^2 := by
    unfold Δ
    rw [vandermonde_sq c d hd v hv hinj, discriminant, map_pow, map_pow]
    ring
  have hn : Δ ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hsq
    exact pow_ne_zero 2 ((map_ne_zero_iff ι (algebraMap k K).injective).mpr
      (pow_ne_zero 3 hd)) hsq.symm
  have hf : σ Δ = Δ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · rw [h, (σ).commutes]
    · rw [h, map_neg, (σ).commutes]
  have hmat : (Matrix.vandermonde v).submatrix p id = (Matrix.vandermonde v).map σ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply, hp, map_pow, id_eq]
  have he := Matrix.det_permute p (Matrix.vandermonde v)
  rw [hmat, ← show σ (Matrix.vandermonde v).det = ((Matrix.vandermonde v).map σ).det from (σ).map_det _] at he
  change σ Δ = _ * Δ at he
  rw [hf] at he
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h
  · exact h
  rw [h] at he
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at he
  letI : CharP K 3 := charP_of_injective_algebraMap' k 3
  have ht : (2 : K) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq K 3]; decide)
  exact False.elim (mul_ne_zero ht hn (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he))

/-- Cycle types omit the fixed points. Thus these are 1+1+1+1, 1+3 and 2+2. -/
theorem even_shapes (p : Equiv.Perm (Fin 4)) (he : Equiv.Perm.sign p = 1) :
    p.cycleType = 0 ∨ p.cycleType = {3} ∨ p.cycleType = {2,2} := by
  have hs := Equiv.Perm.sum_cycleType_le p
  rw [Fintype.card_fin] at hs
  have hm : ∀ n ∈ p.cycleType, 2 ≤ n := fun _ => Equiv.Perm.two_le_of_mem_cycleType
  rw [Equiv.Perm.sign_of_cycleType] at he
  generalize p.cycleType = s at *
  have hc := Multiset.card_nsmul_le_sum hm
  rw [smul_eq_mul] at hc
  have : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases this with h|h|h
  · exact Or.inl (Multiset.card_eq_zero.mp h)
  · obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp h
    simp at hs hm
    interval_cases a <;> first | exact Or.inr (Or.inl rfl) | norm_num at he
  · obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp h
    simp at hs hm
    rw [show a = 2 by omega, show b = 2 by omega]
    exact Or.inr (Or.inr rfl)

include hd in
/-- The permutation really acts by the residue cardinality power on
the enumerated roots. -/
theorem frobenius_permutation :
    ∃ (e : Fin 4 ≃ R) (p : Equiv.Perm (Fin 4)),
      (∀ i, (e (p i)).val = σ (e i).val) ∧ Equiv.Perm.sign p = 1 ∧
      (p.cycleType = 0 ∨ p.cycleType = {3} ∨ p.cycleType = {2,2}) := by
  classical
  let e := (Fintype.equivFinOfCardEq (four_roots c d hd)).symm
  let v (i : Fin 4) := (e i).val
  have hi : Function.Injective v := Subtype.val_injective.comp e.injective
  let f (i : Fin 4) := e.symm ⟨σ (v i), frob_mem c d _ (e i).property⟩
  have hf (i : Fin 4) : v (f i) = σ (v i) := congrArg Subtype.val (e.apply_symm_apply _)
  have hfi : Function.Injective f := by
    intro i j h
    exact hi ((σ).injective ((hf i).symm.trans ((congrArg v h).trans (hf j))))
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  have he := frobenius_even c d hd v (fun i => (e i).property) hi p hf
  exact ⟨e, p, hf, he, even_shapes p he⟩

include hd hno in
theorem double_transposition :
    ∃ (e : Fin 4 ≃ R) (p : Equiv.Perm (Fin 4)),
      (∀ i, (e (p i)).val = σ (e i).val) ∧ p.cycleType = {2,2} := by
  obtain ⟨e,p,hp,_,hshape⟩ := frobenius_permutation c d hd
  have hs : p.support = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true, Equiv.Perm.mem_support]
    intro h
    exact not_fixed c d hno _ (e i).property ((hp i).symm.trans (congrArg (fun j => (e j).val) h))
  have hcard := Equiv.Perm.sum_cycleType p
  rw [hs, Finset.card_univ,Fintype.card_fin] at hcard
  refine ⟨e,p,hp,?_⟩
  rcases hshape with h|h|h
  · simp [h] at hcard
  · simp [h] at hcard
  · exact h

include hd hno in
private theorem frob_twice (x : K) (hx : x ∈ R) : σ (σ x) = x := by
  obtain ⟨e,p,hp,ht⟩ := double_transposition c d hd hno
  have hp2 : p^2 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, ht]
    decide
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  rw [← show (e i).val = x from congrArg Subtype.val hi, ← hp, ← hp]
  rw [pow_two] at hp2
  change (e ((p*p) i)).val = (e i).val
  rw [hp2]
  rfl

include hd hno in
theorem frobenius_pair (x : K) (hx : x ∈ R) :
    x ^ Fintype.card k ≠ x ∧ x ^ (Fintype.card k ^ 2) = x := by
  rw [pow_two (Fintype.card k), pow_mul]
  exact ⟨not_fixed c d hno x hx, frob_twice c d hd hno x hx⟩

include hd hno in
private theorem pair_polynomial (x : K) (hx : x ∈ R) :
    ∃ p : k[X], p.Monic ∧ p.natDegree = 2 ∧
      p.map ι = (X - C x) * (X - C (σ x)) := by
  have hs := frob_twice c d hd hno x hx
  obtain ⟨a, ha⟩ := fixed (k := k) (x + σ x) (by rw [map_add, hs, add_comm])
  obtain ⟨b, hb⟩ := fixed (k := k) (x * σ x) (by rw [map_mul, hs, mul_comm])
  refine ⟨X^2 - C a * X + C b, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg, add_assoc]
    apply monic_X_pow_add
    compute_degree!
  · compute_degree!
  · rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, map_C, ha, hb, C_add, C_mul]
    ring

include hd hno in
/-- The no-root case has factorization type 2 + 2 over the base field. -/
theorem factorization :
    ∃ p q : k[X], p.Monic ∧ q.Monic ∧ p.natDegree = 2 ∧ q.natDegree = 2 ∧
      Irreducible p ∧ Irreducible q ∧ p ≠ q ∧ boundaryQuartic c d = p * q := by
  classical
  obtain ⟨s, hs, hmem, _⟩ := root_finset c d hd
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨z,hz,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,σ x} : Finset K).card < s.card from Finset.card_le_two.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
  obtain ⟨hzx,hzy⟩ : z ≠ x ∧ z ≠ σ x := hout
  rw [hmem] at hx hz
  have hxw : x ≠ σ z := by
    intro he
    apply hzy
    rw [he, frob_twice c d hd hno z hz]
  have hyw : σ x ≠ σ z := fun he => hzx ((σ).injective he).symm
  have hprod := (four_factor c d hd x (σ x) z (σ z) hx (frob_mem c d x hx)
    hz (frob_mem c d z hz) (not_fixed c d hno x hx).symm hzx.symm hxw hzy.symm
    hyw (not_fixed c d hno z hz).symm).1
  obtain ⟨p,hpm,hp,hp'⟩ := pair_polynomial c d hd hno x hx
  obtain ⟨q,hqm,hq,hq'⟩ := pair_polynomial c d hd hno z hz
  have he : boundaryQuartic c d = p*q := by
    apply Polynomial.map_injective (algebraMap k K) (algebraMap k K).injective
    rw [Polynomial.map_mul, hp', hq', hprod]
  have hnr (a : k) : p.eval a * q.eval a ≠ 0 := by
    rw [← eval_mul, ← he]
    simpa [boundaryQuartic] using hno a
  refine ⟨p, q, hpm, hqm, hp, hq, ?_, ?_, ?_, he⟩
  · exact irreducible_of_degree_le_three_of_not_isRoot (by rw [hp]; decide)
      (fun a => left_ne_zero_of_mul (hnr a))
  · exact irreducible_of_degree_le_three_of_not_isRoot (by rw [hq]; decide)
      (fun a => right_ne_zero_of_mul (hnr a))
  · intro heq
    have h := congrArg (eval x) (hp'.symm.trans ((congrArg (Polynomial.map ι) heq).trans hq'))
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at h
    exact mul_ne_zero (sub_ne_zero.mpr hzx.symm) (sub_ne_zero.mpr hxw) h.symm

end

end GL3LLC.ManuscriptMixed.Quartic

namespace GL3LLC.ManuscriptMixed

open CubicParameter CyclicCubicQuotient CubicResidueData ResidualCharThree BoundaryConstruction

open CubicStationaryArithmetic
open CubicResidueData CubicTwistResidue AutomorphicCubic ResidualCharThree
open ArtinTraceCharacter GodementJacquet Section17IwahoriPowers

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : (h:ℤ) < 3*e)
  (N s₀ : F) (hA : A.Depressed N s₀)
  (hs₀ : s₀ = 0 ∨ ord F s₀ = ((-(h:ℤ)):WithTop ℤ))
  (hN : ord F N = ((-(m:ℤ)):WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (v₀ : ringOfIntegers F) (hv₀ : (v₀:F) = s₀ * (ϖ:F)^h)

local notation "C₀" => residueMap F v₀
local notation "B₀" => residueMap F (leadingUnit F ϖ hϖ m N hN)

include hψ hψ₀ hm hp he hlt hA hs₀ hv₀ in
/-- Proposition 15.3. The cyclic value uses the same break, derivative
digit and second-quotient calculation as the manuscript. -/
theorem boundary_quartic_frobenius (had : A.IsAdapted ψ) (ξ : ContinuousQuasiChar A.E)
    (hξ : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ) :
    ((∀ t : ResidueField F, t^4 - C₀*t^3 + B₀^2 ≠ 0) →
      ∃ p q : Polynomial (ResidueField F), p.Monic ∧ q.Monic ∧ p.natDegree = 2 ∧
        q.natDegree = 2 ∧ Irreducible p ∧ Irreducible q ∧ p ≠ q ∧
        boundaryQuartic C₀ B₀ = p * q) ∧
    (∀ (K : Type*) [Field K] (ι : ResidueField F →+* K)
        (y₁ : K), y₁^4 - ι C₀*y₁^3 + (ι B₀)^2 = 0 →
      Nonempty ({y : K // y^4 - ι C₀*y^3 + (ι B₀)^2 = 0 ∧ y ≠ y₁} ≃
        {z : K // z^3-z = -(y₁^2 / ι B₀)})) ∧
    ∀ y : ResidueField F, y^4 - C₀*y^3 + B₀^2 = 0 →
      ∃ (D : CubicParameter F m) (a : ResidueField F) (k χ : ContinuousQuasiChar D.E)
        (hd : D.HasDifferent h),
      A.Same D ∧ D.IsSimple ψ ∧ a ≠ 0 ∧ D.Normalized a ∧
      y^2/B₀ = a * D.derivativeDigit h hd ^ 2 ∧
      D.IsCorrection ψ hψ h a k ∧ D.Corrected ψ k (jmin m h) ∧
      A.BoundaryValues D k ξ (ξ A.paramUnit * ψ.character D.tr) χ ∧
      A.BoundaryInduction D ψ h ξ χ ∧
      ∀ [IsGalois F D.E] (g : D.E ≃ₐ[F] D.E), g ≠ 1 →
        quotient g (quotient g χ) (Units.mk0 (D.pi:D.E) D.uniformizer.ne_zero) =
          absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (h*(y^2/B₀)) := by
  have hB := norm_digit_ne_zero ϖ hϖ N hN
  refine ⟨?_,?_,?_⟩
  · letI := residueFieldFintype F
    exact Quartic.factorization C₀ B₀ hB
  · intro K _ ι y₁ hy
    letI : CharP K 3 := charP_of_injective_ringHom ι.injective 3
    exact ⟨BoundaryArtinSchreier.rootEquiv ((map_ne_zero_iff ι ι.injective).mpr hB) hy⟩
  · intro y hy
    obtain ⟨D,t,a,k,χ,hd,ht,hs,_,_,_,_,ha,hn,hr,hk,hc,hv,_,hind⟩ :=
      A.boundary_normalized_character ψ hψ hψ₀ h hm hp e he hlt N s₀ hA hs₀ hN
        ϖ hϖ v₀ hv₀ y hy had ξ hξ
    refine ⟨D,a,k,χ,hd,⟨t,ht⟩,hs,ha,hn,hr,hk,hc,hv,hind,?_⟩
    intro _ g hg
    exact A.cyclic_second_phase D ψ hψ₀ h hm hd a hn _ hr ξ χ hind g hg

end GL3LLC.ManuscriptMixed

namespace GL3LLC.ManuscriptMixed

open BoundaryOcticPlane BoundaryConstruction Polynomial

open BoundaryResidueAction BoundaryResidueRootPlane CubicTwistResidue
open BoundaryTameSplittingCompletion2

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]
  [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]
  (m h : ℕ) (hm : m = 2*h) (N s : F)
  (hN : ord F N = ((-(m:ℤ) : ℤ) : WithTop ℤ))
  (hs : ord F s = ((-(h:ℤ) : ℤ) : WithTop ℤ))
  [Polynomial.IsSplittingField F T (integralBoundaryOctic s N)]
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
  (hno : ¬ CubicParameter.BoundaryRoot h N s hN ϖ hϖ)
  (ℓ : T) (hℓ : ord T ℓ = (((ramificationIndex F T * m / 4 : ℕ) : ℤ) : WithTop ℤ))

local notation "ι" => algebraMap F T
local notation "ι₀" => algebraMap (ringOfIntegers F) (ringOfIntegers T)
local notation "H" => (Or.inr (Exists.intro h (And.intro hm hs)))
local notation "S₀" => scaledS F T m N s hN H ℓ hℓ
local notation "B₀" => scaledB F T m N s hN H ℓ hℓ
local notation "V" => boundaryRootModule S₀ B₀
local notation "C" => extensionResidueMap F T (residueMap F (leadingUnit F ϖ hϖ h s hs))
local notation "D" => extensionResidueMap F T (residueMap F (leadingUnit F ϖ hϖ m N hN))

include hno in
/-- Remark 15.10, L3714. The projective parametrization identifies an
invariant line with an invariant quartic root. The two irreducible
quadratics given by Proposition 15.3 both exclude such a root. -/
theorem no_stable_line (v : V) (hv : v ≠ 0) :
    ¬ ∀ g, planeAction F T m N s hN H ℓ hℓ g v = v ∨
      planeAction F T m N s hN H ℓ hℓ g v = -v := by
  letI := residueFieldFintype F
  let c := residueMap F (leadingUnit F ϖ hϖ h s hs)
  let d := residueMap F (leadingUnit F ϖ hϖ m N hN)
  have hn : ∀ a : ResidueField F, a^4 - c*a^3 + d^2 ≠ 0 := by
    intro a ha
    exact hno ⟨leadingUnit F ϖ hϖ h s hs,a,rfl,ha⟩
  obtain ⟨p,q,_,_,hp,hq,hip,hiq,_,he⟩ :=
    Quartic.factorization c d (CubicParameter.norm_digit_ne_zero ϖ hϖ N hN) hn
  obtain ⟨u,_,_,_,hroot,hpair,hact⟩ := base_projective F T m h hm N s hN hs ϖ hϖ ℓ hℓ
  intro hfix
  let y := C + u*v.val^2
  have hfix' (g : Gal(T/F)) : action F T g y = y :=
    (hact g v).symm.trans ((hpair _ _).mpr (hfix g))
  obtain ⟨a,ha⟩ := descent F T y hfix'
  have hr : a^4 - c*a^3 + d^2 = 0 := by
    apply (extensionResidueMap F T).injective
    rw [map_add, map_sub, map_pow, map_mul, map_pow, map_pow, map_zero, ha]
    exact (hroot y).mpr ⟨v,hv,rfl⟩
  have heb : (boundaryQuartic c d).eval a = 0 := by simpa [boundaryQuartic] using hr
  rw [he, eval_mul] at heb
  rcases mul_eq_zero.mp heb with hx | hx
  · exact hip.not_isRoot_of_natDegree_ne_one (by omega) (x:=a) hx
  · exact hiq.not_isRoot_of_natDegree_ne_one (by omega) (x:=a) hx

end GL3LLC.ManuscriptMixed

namespace GL3LLC.ManuscriptMixed

open CategoryTheory FiniteGaloisRepresentations SelfTwist

variable {G H : Type} [Group G] [Group H]

private theorem permutation_action (V : FDRep ℂ G) (h : PermutedLines V) :
    ∃ (b : Module.Basis (Fin 3) ℂ V) (p : G →* Equiv.Perm (Fin 3)),
      ∀ g j, ∃ a : ℂˣ, V.ρ g (b j) = (a : ℂ) • b (p g j) := by
  obtain ⟨b, hb⟩ := h
  choose p hp using hb
  have hm (g k : G) : p (g*k) = p g * p k := by
    apply Equiv.Perm.ext
    intro j
    rw [Equiv.Perm.mul_apply]
    obtain ⟨a, ha⟩ := hp (g*k) j
    obtain ⟨u, hu⟩ := hp k j
    obtain ⟨v, hv⟩ := hp g (p k j)
    rw [map_mul, Module.End.mul_apply, hu, map_smul, hv] at ha
    by_contra hn
    have he := congrArg (b.coord (p (g*k) j)) ha
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      if_neg (Ne.symm hn), if_true, smul_eq_mul, mul_zero, mul_one] at he
    exact a.ne_zero he.symm
  exact ⟨b, MonoidHom.mk' p hm, hp⟩

section Weights

variable (p : H → Equiv.Perm (Fin 3))

private def weight (χ : H →* ℂˣ) : Prop :=
  ∃ w : Fin 3 → ℂ, w ≠ 0 ∧ ∀ h j, w ((p h)⁻¹ j) = (χ h : ℂ) * w j

end Weights

section Diagonal

variable (U : FDRep ℂ H) (b : Module.Basis (Fin 3) ℂ U)

private noncomputable def diagonal : Module.End ℂ U →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.pi fun j => (b.coord j).comp (LinearMap.applyₗ (b j))

private theorem diagonal_surjective : Function.Surjective (diagonal U b) := by
  intro w
  refine ⟨b.constr ℂ (fun j => w j • b j), ?_⟩
  funext j
  change b.coord j ((b.constr ℂ (fun k => w k • b k)) (b j)) = w j
  rw [Module.Basis.constr_basis, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply, if_pos rfl, smul_eq_mul, mul_one]

/-- Since the diagonal projection is onto, the trivial self-twist alone
cannot account for all the diagonal entries of a spanning family. -/
private theorem exists_diagonal (hn : Nat.card (X U) = 9) :
    ∃ χ : X U, χ ≠ 1 ∧ diagonal U b (A U χ) ≠ 0 := by
  have hd : Module.finrank ℂ U = 3 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hp : 0 < Module.finrank ℂ U := by omega
  letI := fintype U hp
  have hspan := span_A_eq_top U hp (by rw [← Nat.card_eq_fintype_card, hn, hd]; rfl)
  by_contra! h
  let D := diagonal U b
  have hle : D.range ≤ Submodule.span ℂ {D (A U 1)} := by
    rw [LinearMap.range_le_iff_comap, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨χ, rfl⟩
    change D (A U χ) ∈ Submodule.span ℂ {D (A U 1)}
    by_cases he : χ = 1
    · rw [he]
      exact Submodule.mem_span_singleton_self _
    · rw [show D (A U χ) = 0 from h χ he]
      exact Submodule.zero_mem _
  rw [LinearMap.range_eq_top.mpr (diagonal_surjective U b)] at hle
  have he := eq_top_iff.mpr hle
  have hne : D (A U 1) ≠ 0 := by
    intro hz
    rw [hz, Submodule.span_zero_singleton] at he
    exact bot_ne_top he
  have hf := finrank_span_singleton (K := ℂ) hne
  rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin] at hf
  omega

private theorem coordinate_transport (R : Module.End ℂ U) (σ : Equiv.Perm (Fin 3))
    (a : Fin 3 → ℂˣ) (ha : ∀ j, R (b j) = (a j : ℂ) • b (σ j)) (j : Fin 3) (v : U) :
    b.coord (σ j) (R v) = (a j : ℂ) * b.coord j v := by
  have h : (b.coord (σ j)).comp R = (a j : ℂ) • b.coord j := by
    apply b.ext
    intro k
    rw [LinearMap.comp_apply, ha, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      Module.Basis.repr_self_apply]
    simp only [σ.injective.eq_iff]
    split
    · subst k
      rfl
    · simp
  exact DFunLike.congr_fun h v

private theorem diagonal_weight (q : H → Equiv.Perm (Fin 3))
    (hq : ∀ h j, ∃ a : ℂˣ, U.ρ h (b j) = (a : ℂ) • b (q h j))
    (χ : X U) :
    ∀ h j, diagonal U b (A U χ) ((q h)⁻¹ j) =
      (χ.val h : ℂ) * diagonal U b (A U χ) j := by
  intro h j
  obtain ⟨k, rfl⟩ := (q h).surjective j
  have hinv : (q h)⁻¹ (q h k) = k := (q h).symm_apply_apply k
  rw [hinv]
  change b.coord k (A U χ (b k)) = (χ.val h : ℂ) * b.coord (q h k) (A U χ (b (q h k)))
  choose a ha using hq h
  have he := congrArg (fun R : Module.End ℂ U => b.coord (q h k) (R (b k)))
    (rho_mul_A U χ h)
  simp only [Module.End.mul_apply, LinearMap.smul_apply, coordinate_transport U b (U.ρ h)
    (q h) a ha, ha, map_smul, smul_eq_mul] at he
  apply mul_left_cancel₀ (a k).ne_zero
  exact he.trans (mul_left_comm _ _ _)

end Diagonal

private theorem weight_conjugate (i : H →* G) (p : G →* Equiv.Perm (Fin 3))
    (g : G) (f : H ≃* H) (hf : ∀ h, i (f h) = g * i h * g⁻¹)
    (χ : H →* ℂˣ) (hw : weight (fun h => p (i h)) χ) :
    weight (fun h => p (i h)) (χ.comp f.toMonoidHom) := by
  obtain ⟨w, hn, he⟩ := hw
  refine ⟨fun j => w (p g j), ?_, ?_⟩
  · intro h
    apply hn
    funext j
    obtain ⟨k, rfl⟩ := (p g).surjective j
    exact congrFun h k
  · intro h j
    have hp : (p (i (f h)))⁻¹ * p g = p g * (p (i h))⁻¹ := by
      rw [hf, map_mul, map_mul, map_inv]
      group
    change w (p g ((p (i h))⁻¹ j)) = (χ (f h) : ℂ) * w (p g j)
    change ∀ h j, w ((p (i h))⁻¹ j) = (χ h : ℂ) * w j at he
    rw [← he, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hp]

private theorem character_coordinate {I M : Type} [Fintype I] [AddCommGroup M] [Module ℂ M]
    (B : Module.Basis I ℂ M) (u : H → M →ₗ[ℂ] M) (ρ : I → H →* ℂˣ)
    (hu : ∀ g i, u g (B i) = (ρ i g : ℂ) • B i)
    (χ : H →* ℂˣ) (w : M) (hw : ∀ g, u g w = (χ g : ℂ) • w)
    (i : I) (hi : B.coord i w ≠ 0) : χ = ρ i := by
  classical
  have he (g : H) : (B.coord i).comp (u g) = (ρ i g : ℂ) • B.coord i := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply,hu,map_smul,LinearMap.smul_apply,
      Module.Basis.coord_apply,Module.Basis.repr_self_apply]
    split
    · subst j; rfl
    · simp
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply mul_right_cancel₀ hi
  have h := DFunLike.congr_fun (he g) w
  rw [LinearMap.comp_apply,hw,map_smul,LinearMap.smul_apply] at h
  exact h

section Diagonal

variable (U : FDRep ℂ H) (b : Module.Basis (Fin 3) ℂ U)

/-- The algebra of diagonal operators is the range of this injection. -/
noncomputable def diagMap : (Fin 3 → ℂ) →ₗ[ℂ] Module.End ℂ U where
  toFun w := b.constr ℂ (fun j => w j • b j)
  map_add' w z := by
    apply b.ext
    intro j
    simp only [Module.Basis.constr_basis,LinearMap.add_apply,Pi.add_apply,add_smul]
  map_smul' c w := by
    apply b.ext
    intro j
    simp only [Module.Basis.constr_basis,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul]

private theorem diagMap_apply (w : Fin 3 → ℂ) (j : Fin 3) :
    diagMap U b w (b j) = w j • b j := by
  change b.constr ℂ (fun k => w k • b k) (b j) = _
  rw [Module.Basis.constr_basis]

private theorem diagonal_of_map (w : Fin 3 → ℂ) : diagonal U b (diagMap U b w) = w := by
  funext j
  change b.coord j (diagMap U b w (b j)) = w j
  rw [diagMap_apply,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self_apply,
    if_pos rfl,smul_eq_mul,mul_one]

private theorem diagonal_component (hn : Nat.card (X U) = 9)
    (q : H → Equiv.Perm (Fin 3))
    (hq : ∀ h j, ∃ a : ℂˣ, U.ρ h (b j) = (a : ℂ) • b (q h j))
    (χ : X U) (w : Fin 3 → ℂ) (hw : w = diagonal U b (A U χ)) (hwn : w ≠ 0)
    (he : ∀ h j, w ((q h)⁻¹ j) = (χ.val h : ℂ) * w j) : diagMap U b w = A U χ := by
  have hd : Module.finrank ℂ U = 3 := by rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
  have hp : 0 < Module.finrank ℂ U := by omega
  letI := SelfTwist.fintype U hp
  let B := SelfTwist.basis U hp (by rw [← Nat.card_eq_fintype_card,hn,hd]; rfl)
  let u : H → Module.End ℂ U →ₗ[ℂ] Module.End ℂ U := fun g =>
    { toFun := fun z => U.ρ g * z * U.ρ g⁻¹
      map_add' := by intros; simp [mul_add,add_mul]
      map_smul' := by intros; simp }
  have hu (g : H) (η : X U) : u g (B η) = (η.val g : ℂ) • B η := by
    unfold B
    rw [SelfTwist.basis_apply]
    exact conjugate_A U η g
  let Z := diagMap U b w
  have hz (g : H) : u g Z = (χ.val g : ℂ) • Z := by
    have hr : U.ρ g * Z = (χ.val g : ℂ) • Z * U.ρ g := by
      apply b.ext
      intro j
      obtain ⟨a, ha⟩ := hq g j
      have hw' := he g (q g j)
      rw [show (q g)⁻¹ (q g j) = j from (q g).symm_apply_apply _] at hw'
      unfold Z
      rw [Module.End.mul_apply, diagMap_apply, map_smul, ha, Module.End.mul_apply,
        LinearMap.smul_apply, ha, map_smul, diagMap_apply,hw',smul_smul,smul_smul,smul_smul]
      ring_nf
    change U.ρ g * Z * U.ρ g⁻¹ = _
    rw [hr,mul_assoc, ← map_mul,mul_inv_cancel,map_one,mul_one]
  have hz' : Z = B.coord χ Z • A U χ := by
    conv => lhs; rw [← B.sum_repr Z]
    rw [Finset.sum_eq_single χ]
    · unfold B
      rw [SelfTwist.basis_apply]; rfl
    · intro η _ hη
      have hzero : B.coord η Z = 0 := by
        by_contra h
        exact hη (Subtype.ext (character_coordinate B u (fun x => x.val)
          hu χ.val Z hz η h).symm)
      rw [← Module.Basis.coord_apply,hzero,zero_smul]
    · simp
  have heq := congrArg (diagonal U b) hz'
  unfold Z at heq
  rw [diagonal_of_map,map_smul,←hw] at heq
  have hone : B.coord χ Z = 1 :=
    smul_left_injective ℂ hwn (heq.symm.trans (one_smul ℂ w).symm)
  rw [hone,one_smul] at hz'
  exact hz'

end Diagonal

private theorem character_independent (p : H → Equiv.Perm (Fin 3))
    (χ : Fin 3 → H →* ℂˣ) (hi : Function.Injective χ) (w : Fin 3 → Fin 3 → ℂ)
    (hw : ∀ i, w i ≠ 0)
    (he : ∀ i h j, w i ((p h)⁻¹ j) = (χ i h : ℂ) * w i j) :
    LinearIndependent ℂ w := by
  let ψ : Fin 3 → H →* ℂ := fun i => (Units.coeHom ℂ).comp (χ i)
  have hinj : Function.Injective ψ := by
    intro i j hij
    exact hi (MonoidHom.ext fun h => Units.ext (DFunLike.congr_fun hij h))
  have hind : LinearIndependent ℂ (fun i : Fin 3 => (ψ i : H → ℂ)) :=
    (linearIndependent_monoidHom H ℂ).comp ψ hinj
  rw [linearIndependent_iff'] at hind ⊢
  intro S c hc i hi
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hw i)
  have hsum : ∑ η ∈ S, (c η * w η j) • (ψ η : H → ℂ) = 0 := by
    funext h
    have ht := congrFun hc ((p h)⁻¹ j)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, he] at ht ⊢
    refine Eq.trans (Finset.sum_congr rfl ?_) ht
    intro η _
    change c η * w η j * (χ η h : ℂ) = _
    ac_rfl
  exact (mul_eq_zero.mp (hind S (fun η => c η * w η j) hsum i hi)).resolve_right hj

/-- Remark 15.10, L3717–3721. In the actual diagonal algebra the
identity and the first two powers of a nontrivial intertwiner form an
independent spanning family. Stability forces precisely its two possible
nontrivial weights on every translate. -/
theorem diagonal_decomposition (U : FDRep ℂ H) (b : Module.Basis (Fin 3) ℂ U)
    (hn : Nat.card (X U) = 9) (q : H → Equiv.Perm (Fin 3))
    (hq : ∀ h j, ∃ a : ℂˣ, U.ρ h (b j) = (a : ℂ) • b (q h j)) :
    ∃ χ : X U, χ ≠ 1 ∧
      (∃ w : Fin 3 → ℂ, w ≠ 0 ∧ ∀ h j, w ((q h)⁻¹ j) = (χ.val h : ℂ) * w j) ∧
      LinearIndependent ℂ (fun i : Fin 3 => A U χ ^ i.val) ∧
      Submodule.span ℂ (Set.range (fun i : Fin 3 => A U χ ^ i.val)) = (diagMap U b).range ∧
      ∀ η : H →* ℂˣ, η ≠ 1 →
        (∃ w : Fin 3 → ℂ, w ≠ 0 ∧ ∀ h j, w ((q h)⁻¹ j) = (η h : ℂ) * w j) →
        η = χ.val ∨ η = χ.val⁻¹ := by
  obtain ⟨χ, hχ, he⟩ := exists_diagonal U b hn
  let w := diagonal U b (A U χ)
  have hw' : ∀ h j, w ((q h)⁻¹ j) = (χ.val h : ℂ) * w j := diagonal_weight U b q hq χ
  have hA := diagonal_component U b hn q hq χ w rfl he hw'
  have hc := pow_finrank U χ.val χ.property
  rw [Module.finrank_eq_card_basis b,Fintype.card_fin] at hc
  let ξ : H →* ℂˣ := χ.val
  change ξ ^ 3 = 1 at hc
  have hne : ξ ≠ 1 := fun h => hχ (Subtype.ext h)
  have hi : ξ ^ 2 = ξ⁻¹ := by
    ext g : 1
    have hg : ξ g ^ 3 = 1 := by simpa using DFunLike.congr_fun hc g
    rw [MonoidHom.pow_apply,MonoidHom.inv_apply]
    exact (mul_eq_one_iff_eq_inv (a := ξ g ^ 2) (b := ξ g)).mp (by rw [←pow_succ]; exact hg)
  have hs : ξ ^ 2 ≠ 1 := by
    rw [hi]
    intro h
    apply hne
    ext g : 1
    have hg := DFunLike.congr_fun h g
    simpa using hg
  have hss : ξ ^ 2 ≠ ξ := by
    intro h
    apply hne
    ext g : 1
    have hg := DFunLike.congr_fun h g
    rw [MonoidHom.pow_apply,pow_two] at hg
    exact mul_right_cancel (hg.trans (one_mul (ξ g)).symm)
  let χ' (i : Fin 3) := ξ ^ i.val
  have c0 : χ' 0 = 1 := by ext g : 1; simp [χ']
  have c1 : χ' 1 = ξ := by ext g : 1; simp [χ']
  have c2 : χ' 2 = ξ ^ 2 := rfl
  let W (i : Fin 3) := w ^ i.val
  have hinj : Function.Injective χ' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [c0,c1,c2,hne,hs,hss,Ne.symm hne,Ne.symm hs,Ne.symm hss]
  have hnw (i : Fin 3) : W i ≠ 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp he
    intro h
    exact pow_ne_zero i.val hj (by simpa [W,w] using congrFun h j)
  have hew (i : Fin 3) (g : H) (j : Fin 3) :
      W i ((q g)⁻¹ j) = (χ' i g : ℂ) * W i j := by
    simp only [W,χ',Pi.pow_apply,hw',mul_pow,MonoidHom.pow_apply]
    simp [ξ]
  have hlin := character_independent q χ' hinj W hnw hew
  have htop := hlin.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_pi])
  have hpow : (fun i : Fin 3 => A U χ ^ i.val) = (diagMap U b) ∘ W := by
    funext i
    rw [← hA,Function.comp_apply]
    apply b.ext
    intro j
    fin_cases i <;> simp [W,pow_two,Module.End.mul_apply,diagMap_apply,mul_smul]
  refine ⟨χ,hχ,⟨w,he,hw'⟩,?_,?_,?_⟩
  · rw [hpow]
    exact hlin.map' (diagMap U b) (LinearMap.ker_eq_bot.mpr
      (Function.LeftInverse.injective (diagonal_of_map U b)))
  · rw [hpow,Set.range_comp, ← Submodule.map_span,htop,Submodule.map_top]
  · rintro η hη ⟨z,hz,hz'⟩
    let B := Module.Basis.mk hlin htop.ge
    let u : H → (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := fun g =>
      { toFun := fun v j => v ((q g)⁻¹ j)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hu (g : H) (i : Fin 3) : u g (B i) = (χ' i g : ℂ) • B i := by
      unfold B
      rw [Module.Basis.mk_apply]
      exact funext (hew i g)
    obtain ⟨i,hi'⟩ : ∃ i, B.coord i z ≠ 0 := by
      by_contra! h
      apply hz
      conv => lhs; rw [← B.sum_repr z]
      simp [← Module.Basis.coord_apply,h]
    have heq := character_coordinate B u χ' hu η z (fun g => funext (hz' g)) i hi'
    fin_cases i
    · exact (hη (heq.trans c0)).elim
    · exact Or.inl (heq.trans c1)
    · exact Or.inr (heq.trans hi)

/-- A system of three permuted lines forces a conjugation-invariant
order-three subgroup of the self-twist group of the restriction. -/
theorem invariant_line_of_permuted (V : FDRep ℂ G) (i : H →* G) (U : FDRep ℂ H)
    (hi : Nonempty (resRep i V ≅ U)) (hn : Nat.card (X U) = 9)
    (f : G → H ≃* H) (hf : ∀ g h, i (f g h) = g * i h * g⁻¹)
    (hperm : PermutedLines V) :
    ∃ χ : X U, χ ≠ 1 ∧ ∀ g, χ.val.comp (f g).toMonoidHom = χ.val ∨
      χ.val.comp (f g).toMonoidHom = χ.val⁻¹ := by
  obtain ⟨b, p, hp⟩ := permutation_action V hperm
  obtain ⟨j⟩ := hi
  let b' : Module.Basis (Fin 3) ℂ (resRep i V) := b
  let d := b'.map (FDRep.isoToLinearEquiv j)
  have hq (h : H) (k : Fin 3) : ∃ a : ℂˣ, U.ρ h (d k) = (a : ℂ) • d (p (i h) k) := by
    obtain ⟨a, ha⟩ := hp (i h) k
    refine ⟨a, ?_⟩
    have ha' : (resRep i V).ρ h (b' k) = (a : ℂ) • b' (p (i h) k) := ha
    simp only [d, Module.Basis.map_apply, FDRep.Iso.conj_ρ j, LinearEquiv.conj_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ha', map_smul]
  obtain ⟨χ,hχ,hw,_,_,hclass⟩ := diagonal_decomposition U d hn (fun h => p (i h)) hq
  have hne : χ.val ≠ 1 := fun h => hχ (Subtype.ext h)
  refine ⟨χ,hχ,fun g => hclass _ ?_
    (weight_conjugate i p g (f g) (hf g) χ.val hw)⟩
  intro ht
  apply hne
  apply MonoidHom.ext
  intro h
  obtain ⟨k, rfl⟩ := (f g).surjective h
  exact DFunLike.congr_fun ht k

end GL3LLC.ManuscriptMixed

namespace GL3LLC.ManuscriptMixed

open CategoryTheory LocalWeil BoundaryCharacterAction BoundaryOcticPlane
open BoundaryTameSplittingCompletion2 BoundaryProjectiveTwist

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]
  [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (h : ℕ) (hm : m = 2*h) (hs : ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  (π : ringOfIntegers F) (hπ : (ValuativeRel.valuation F).IsUniformizer (π:F))
  (hno : ¬ CubicParameter.BoundaryRoot h N s hN π hπ)
  [Polynomial.IsSplittingField F T (integralBoundaryOctic s N)]
  (b : ℕ) (hb : ramificationIndex F T * m = 4*b) (hb₀ : 0 < b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (φ : LocalAddCharData T) (hφ : φ.conductor = -1)
  (τ : FDRep ℂ (W T)) (hsmooth : smooth T τ)
  (hd : Module.finrank ℂ τ = 3) (hn : Nat.card (SelfTwist.X τ) = 9)
  (hdigits : BoundaryTwistDigits.Realizes T b φ ϖ (selfTwists T τ)
    (scaledS F T m N s hN (Or.inr ⟨h,hm,hs⟩) ((ϖ:T)^b) (BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ))
    (scaledB F T m N s hN (Or.inr ⟨h,hm,hs⟩) ((ϖ:T)^b) (BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ)))
  (hφg : ∀ g : T ≃ₐ[F] T, ∀ x : T, φ.character (g x) = φ.character x)
  (hx : ∀ g : T ≃ₐ[F] T, ∀ η ∈ selfTwists T τ, pull g η ∈ selfTwists T τ)

local notation "ℓ" => (ϖ:T)^b
local notation "H₀" => BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ

include hb₀ hφ hsmooth hd hn hdigits hφg hx hno in
/-- An extension of the matched representation from the quartic splitting
field admits no system of three permuted lines. -/
theorem primitive (R : FDRep ℂ (W F)) (i : Nonempty (LocalWeil.restrict F T R ≅ τ)) :
    ¬ SelfTwist.PermutedLines R := by
  intro hperm
  obtain ⟨χ, hχ, hconj⟩ := invariant_line_of_permuted R (inclusion F T) τ i hn
    (conjugation F T) (inclusion_conjugation F T) hperm
  obtain ⟨e, he⟩ := hdigits
  let j := selfTwistsEquiv T τ hsmooth hd
  let v := (e (j.symm χ)).toAdd
  have hv : v ≠ 0 := by
    intro hz
    apply hχ
    apply j.symm.injective
    apply e.injective
    rw [map_one, map_one]
    exact congrArg Multiplicative.ofAdd hz
  apply no_stable_line F T m h hm N s hN hs π hπ hno ℓ H₀ v hv
  intro g
  obtain ⟨t, ht⟩ := projection_surjective F T (galoisEmbedding F T) g.symm
  let d := relabel F T τ hsmooth hd hx g.symm
  have hdχ : (d χ).val = χ.val.comp (conjugation F T t).toMonoidHom := by
    apply MonoidHom.ext
    intro w
    unfold d
    rw [← ht]
    exact relabel_conjugation F T τ hsmooth hd hx t χ w
  have hact : (e (j.symm (d χ))).toAdd = planeAction F T m N s hN (Or.inr ⟨h,hm,hs⟩) ℓ H₀ g v :=
    digit_equivariant F T m N s hN (Or.inr ⟨h,hm,hs⟩) b hb₀ ϖ hϖ H₀ φ hφ g.symm (hφg g.symm)
      (selfTwists T τ) e he (j.symm χ) (j.symm (d χ))
      (relabel_pull F T τ hsmooth hd hx g.symm χ)
  rw [← hact]
  rcases hconj t with h | h
  · left
    rw [show d χ = χ from Subtype.ext (hdχ.trans h)]
  · right
    rw [show d χ = χ⁻¹ from Subtype.ext (hdχ.trans h), map_inv, map_inv]
    rfl

end GL3LLC.ManuscriptMixed
