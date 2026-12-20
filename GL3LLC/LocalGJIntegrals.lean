import GL3LLC.LocalGJCosets
import GL3LLC.LocalGJLaurent

/-!
# Evaluation of the two Laurent polynomials

The primal integral is supported at determinant order zero. For the
dual integral, only the orders 3(n − M) occur. The central character,
the finite Fourier sum, and the common congruence volume are computed
on each of these pieces before taking any sum over determinant orders.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.LocalUnram.GJ

open GodementJacquet RankThree
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable {M : ℕ} (χ Φ : GM F M → ℂ) (ω : ContinuousQuasiChar F)

/-- Package the finite sum of smooth coefficients, deriving its scalar
action from the given central character. -/
theorem sum_data (a : AutoClass F) (hω : a.Scalar ω) (hc : CompactCoefficient F a χ) :
    ∃ f ∈ Submodule.span ℂ {u | IsCoefficient F a.out.rep u},
      (∀ g, f g ≠ 0 → ∃ (t : Fˣ) (k : K F), g = scalar F t * includeK F k) ∧
      (∀ k, f (includeK F k)⁻¹ = χ (reduce F M k)) ∧
      ∀ (t : Fˣ) g, f (scalar F t * g) = (ω t : ℂ) * f g := by
  obtain ⟨n,b,hb,hs,hk⟩ := hc
  have hw : a.out.Scalar ω := by
    rw [← Auto.scalar_cls, show a.out.cls = a from Quotient.out_eq a]
    exact hω
  refine ⟨∑ i, b i,Submodule.sum_mem _ (fun i _ => Submodule.subset_span (hb i)),?_,?_,?_⟩
  · simpa only [Finset.sum_apply] using hs
  · simpa only [Finset.sum_apply] using hk
  · intro t g
    simp only [Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨v,l,h,_⟩ := hb i
    rw [h,h g,map_mul,Module.End.mul_apply,scalar,hw,map_smul,smul_eq_mul]

variable [MeasurableSpace (Group3 F)] [BorelSpace (Group3 F)]
  (dg : Measure (Group3 F)) [dg.IsHaarMeasure]
  (f : Group3 F → ℂ) (hm : 0 < M)
  (hk : ∀ k, f (includeK F k)⁻¹ = χ (reduce F M k))

include hm hk in
theorem primal :
    Laurent F dg (liftTest F Φ) f ∧
      ∀ z, evaluate F (coefficient F dg (liftTest F Φ) f) z =
        (dg.real (fiber F (1 : GM F M)) : ℂ) * ∑ x, Φ x * χ x⁻¹ := by
  let P := piece F (liftTest F Φ) f
  have h (d : ℤ) (g) (hg : P d g ≠ 0) : d = 0 ∧ ∃ k : K F, g = includeK F k := by
    obtain ⟨hd,hx,_⟩ := piece_support F _ _ _ _ hg
    obtain ⟨x,hx'⟩ := lift_support F Φ _ hx
    obtain ⟨k,rfl,_⟩ := (mem_fiber F hm x g).mp hx'
    exact ⟨WithTop.coe_injective (α := ℤ) (hd.symm.trans (ord_det_K F k)),k,rfl⟩
  have hz (d : ℤ) (hd : d ≠ 0) : P d = 0 := by
    funext g
    exact by_contra fun hg => hd (h d g hg).1
  have hz' (d : ℤ) (hd : d ≠ 0) : coefficient F dg (liftTest F Φ) f d = 0 := by
    change (∫ g, P d g ∂dg) = 0
    simp only [hz d hd,Pi.zero_apply,integral_zero]
  have hv (k : K F) : P 0 (1 * includeK F k) = Φ (reduce F M k) * χ (reduce F M k)⁻¹ := by
    have he : f (includeK F k) = χ (reduce F M k)⁻¹ := by simpa using hk k⁻¹
    rw [one_mul]
    unfold P piece
    rw [WithTop.coe_zero,if_pos (ord_det_K F k),lift_value F Φ (in_fiber F k M),he]
  have hc (g) (hg : P 0 g ≠ 0) : ∃ k : K F, g = 1 * includeK F k := by
    simpa only [one_mul] using (h _ _ hg).2
  obtain ⟨hi,he⟩ := integrate_cosets F dg hm 1 (P 0) (fun x => Φ x * χ x⁻¹) hv hc
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro d
    by_cases hd : d = 0
    · exact hd.symm ▸ hi
    · change Integrable (P d) dg
      rw [hz d hd]
      exact integrable_zero _ _ _
  · apply (Set.finite_singleton 0).subset
    intro d hd
    exact by_contra fun hn => hd (hz' d hn)
  · intro z
    rw [evaluate,tsum_eq_single 0]
    · simp only [Int.cast_zero,neg_zero,zero_mul,Complex.cpow_zero,one_mul]
      exact he
    · intro d hd
      rw [hz' d hd,mul_zero]

variable (π : Fˣ) (hπ : ord F (π:F) = 1)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)
  [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
  (μ : Measure (Mat F)) [μ.IsAddHaarMeasure] (hd : SelfDual F ψ μ)
  (hs : ∀ g, f g ≠ 0 → ∃ (t : Fˣ) (k : K F), g = scalar F t * includeK F k)
  (hw : ∀ (t : Fˣ) g, f (scalar F t * g) = (ω t : ℂ) * f g)

omit [MeasurableSpace (Group3 F)] [BorelSpace (Group3 F)] in
include hπ hψ hs in
theorem dual_support (d : ℤ) (g : Group3 F)
    (hg : piece F (fourier F ψ μ (liftTest F Φ)) (fun x => f x⁻¹) d g ≠ 0) :
    ∃ (n : ℕ) (k : K F), d = index M n ∧ g = scalar F (scale F π M n) * includeK F k := by
  obtain ⟨he,hY,hf⟩ := piece_support F _ _ _ _ hg
  have hy : g.val ∈ box F (-(M:ℤ)) :=
    by_contra fun hn => hY (fourier_vanish F ψ hψ μ _ (lift_shift F Φ) _ hn)
  obtain ⟨n,k,rfl⟩ := scaled_cover F π hπ g hy (hs g⁻¹ hf)
  exact ⟨n,k,WithTop.coe_injective (α := ℤ) (he.symm.trans (scaled_ord F π hπ M n k)),rfl⟩

omit [MeasurableSpace (Group3 F)] [BorelSpace (Group3 F)]
    [MeasurableSpace (Mat F)] [BorelSpace (Mat F)] in
include hk hw in
theorem scalar_value (n : ℕ) (k : K F) :
    f (scalar F (scale F π M n) * includeK F k)⁻¹ =
      (ω π:ℂ)^((M:ℤ)-n) * χ (reduce F M k) := by
  rw [scalar_commute,mul_inv_rev,← map_inv,hw,hk,scale,← zpow_neg,neg_sub,
    map_zpow,Units.val_zpow_eq_zpow_val]

include hm hk hπ hψ hd hs hw in
theorem dual_index (n : ℕ) :
    let T := fourier F ψ μ (liftTest F Φ)
    Integrable (piece F T (fun g => f g⁻¹) (index M n)) dg ∧
      coefficient F dg T (fun g => f g⁻¹) (index M n) =
        (dg.real (fiber F (1 : GM F M)) : ℂ) *
          ((ω π:ℂ)^((M:ℤ)-n) * ((residueCard F:ℂ)^(9*M))⁻¹ *
            dual F (matrixPhase F M π ψ) Φ χ n) := by
  let z := scalar F (scale F π M n)
  let P := piece F (fourier F ψ μ (liftTest F Φ)) (fun g => f g⁻¹) (index M n)
  let v := fun x : GM F M =>
    (ω π:ℂ)^((M:ℤ)-n) * ((residueCard F:ℂ)^(9*M))⁻¹ *
      ((∑ y, Φ y * matrixPhase F M π ψ n (y*x)) * χ x)
  have hv (k : K F) : P (z * includeK F k) = v (reduce F M k) := by
    dsimp only [P,piece,z,v]
    rw [if_pos (scaled_ord F π hπ M n k),fourier_scaled F π hπ ψ hψ μ hd,
      scalar_value F χ ω f hk π hw n k]
    ring
  have hc (g) (hg : P g ≠ 0) : ∃ k : K F, g = z * includeK F k := by
    obtain ⟨m,k,he,hg'⟩ := dual_support F Φ f π hπ ψ hψ μ hs _ g hg
    have : n = m := index_injective M he
    subst m
    exact ⟨k,hg'⟩
  obtain ⟨hi,he⟩ := integrate_cosets F dg hm z P v hv hc
  refine ⟨hi,he.trans ?_⟩
  simp only [v,dual,Finset.mul_sum]

include hm hk hπ hψ hd hs hw in
theorem dual_integral
    (hfin : (Function.support (dual F (matrixPhase F M π ψ) Φ χ)).Finite) :
    let T := fourier F ψ μ (liftTest F Φ)
    Laurent F dg T (fun g => f g⁻¹) ∧
      ∀ z, evaluate F (coefficient F dg T (fun g => f g⁻¹)) z =
        (dg.real (fiber F (1 : GM F M)) : ℂ) *
          ∑' n : ℕ, (ω π:ℂ)^((M:ℤ)-n) *
            (residueCard F:ℂ) ^ (3*((M:ℂ)-n)*z) *
            ((residueCard F:ℂ)^(9*M))⁻¹ *
            dual F (matrixPhase F M π ψ) Φ χ n := by
  let T := fourier F ψ μ (liftTest F Φ)
  let P := piece F T (fun g => f g⁻¹)
  let c := coefficient F dg T (fun g => f g⁻¹)
  have h := dual_index F χ Φ ω dg f hm hk π hπ ψ hψ μ hd hs hw
  have hz (d : ℤ) (h' : d ∉ Set.range (index M)) : P d = 0 := by
    funext g
    by_contra hg
    obtain ⟨n,k,he,_⟩ := dual_support F Φ f π hπ ψ hψ μ hs d g hg
    exact h' ⟨n,he.symm⟩
  have hr (d : ℤ) (h' : c d ≠ 0) : d ∈ Set.range (index M) := by
    by_contra hn
    apply h'
    change (∫ g, P d g ∂dg) = 0
    simp only [hz d hn, Pi.zero_apply, integral_zero]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro d
    by_cases h' : d ∈ Set.range (index M)
    · obtain ⟨n,rfl⟩ := h'
      exact (h n).1
    · change Integrable (P d) dg
      rw [hz d h']
      exact integrable_zero _ _ _
  · apply (hfin.image (index M)).subset
    intro d hd'
    obtain ⟨n,rfl⟩ := hr d hd'
    refine ⟨n,?_,rfl⟩
    intro hn
    apply hd'
    rw [(h n).2,hn,mul_zero,mul_zero]
  · intro z
    let w := fun d : ℤ => (residueCard F:ℂ)^(-(d:ℂ)*z) * c d
    have hw' : Function.support w ⊆ Set.range (index M) :=
      fun d h' => hr d (right_ne_zero_of_mul h')
    change (∑' d, w d) = _
    rw [← (index_injective M).tsum_eq hw',← tsum_mul_left]
    apply tsum_congr
    intro n
    have hcast : -(index M n : ℂ) = 3 * ((M:ℂ)-n) := by
      simp only [index,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
      ring
    dsimp only [w,c,T]
    rw [(h n).2,hcast]
    ring

end
end GL3LLC.LocalUnram.GJ
