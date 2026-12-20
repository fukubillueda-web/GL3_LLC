import GL3LLC.FourierConjugateCharts
import GL3LLC.FourierIntegralChart

/-!
# Integral transport on the normalized Artin–Schreier cover

Remove the constant over the geometric field by a single choice
of α. The new additive coordinate change is an affine expression
plus two bounded functions. Evaluating at zero and one shows both
affine coefficients are integral, so it reduces on the affine line.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier Polynomial
namespace GL3LLC.Fourier.Component
open WittPolar LaurentEmbedding TamePower Quartic CategoryTheory
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L]
  [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]

variable (S : Cover k) (τ : ContinuousQuasiChar k⸨X⸩)
  (D : Frame L) (i : L →ₐ[k⸨X⸩] Ω k) (A : Sheet L)

namespace Frame

open Polynomial LocalWeil

private theorem as_integral {R : Type} [CommRing R] [Nontrivial R]
    {E : Type} [Field E] [Algebra R E] {x : E}
    (h : IsIntegral R (Curve.coboundary x)) : IsIntegral R x := by
  apply IsIntegral.of_aeval_monic (p := (X^3 - X : R[X]))
  · apply monic_X_pow_sub
    simp
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
    decide
  · rw [map_sub,map_pow,aeval_X]
    exact h

omit [Finite k] [CharP k 3] in
theorem constant_root (x : Ω k) : ∃ α, Curve.coboundary α = x := by
  obtain ⟨α,h⟩ := IsAlgClosed.exists_root (X^3-X-C x) (by
    apply ne_of_gt
    have h₁ : (X^3 - X : (Ω k)[X]).degree = 3 := by
      rw [degree_sub_eq_left_of_degree_lt (by simp),degree_X_pow]
      rfl
    rw [degree_sub_eq_left_of_degree_lt,h₁]
    · norm_num
    rw [h₁]
    exact degree_C_le.trans_lt (by norm_num))
  exact ⟨α, sub_eq_zero.mp (by simpa [IsRoot,Curve.coboundary] using h)⟩

variable (g : W k⸨X⸩) (hg : D.Stable i g)

def offset := (g.val (i D.b) - i D.b) / i D.r
def ratio := g.val (i D.r) / i D.r

theorem move_coordinate (hd : D.good) (y : D.tube i) :
    D.ev i (D.move i g hg y) (chartX L) =
      D.offset i g + D.ratio i g * g.val (D.ev i y (chartX L)) := by
  have hr := (map_ne_zero i).mpr hd.1
  have hr' := (map_ne_zero_iff g.val g.val.injective).mpr hr
  rw [(D.ev_spec i _).2.1,(D.ev_spec i _).2.1,offset,ratio,map_div₀,map_sub]
  change (g.val y.val - _) / _ = _
  field_simp
  ring

def point (z : Ω k) (h : D.good) (hz : IsIntegral (ringOfIntegers k⸨X⸩) z) : D.tube i :=
  ⟨i D.b + z * i D.r, by
    change IsIntegral _ ((_ - i D.b) / i D.r)
    rwa [add_sub_cancel_left,mul_div_cancel_right₀ _ ((map_ne_zero i).mpr h.1)]⟩

theorem point_X (z : Ω k) (h : D.good) (hz : IsIntegral (ringOfIntegers k⸨X⸩) z) :
    D.ev i (D.point i z h hz) (chartX L) = z := by
  rw [(D.ev_spec i _).2.1]
  change (i D.b + z * i D.r - i D.b) / _ = z
  rw [add_sub_cancel_left,mul_div_cancel_right₀ _ ((map_ne_zero i).mpr h.1)]

def intercept (α : Ω k) := g.val α - α - i A.l * D.offset i g
def slope := g.val (i A.l) - i A.l * D.ratio i g

theorem affine_shift (h : D.good) (α : Ω k) (y : D.tube i) :
    g.val α - α + D.shift i A g hg y =
      D.intercept i A g α + D.slope i A g * g.val (D.ev i y (chartX L)) +
      g.val (D.ev i y A.w) - D.ev i (D.move i g hg y) A.w := by
  simp only [intercept,slope,shift,correction,map_add,map_mul,D.move_coordinate i g hg h y]
  ring

theorem reduced_shift (h : D.good) (hf : D.fits S A) (ha : D.Preserves i A g hg)
    (α : Ω k) (hα : Curve.coboundary α = i D.κ) (y : D.tube i) :
    Curve.coboundary (g.val α - α + D.shift i A g hg y) =
      D.ev i (D.move i g hg y) D.Q - g.val (D.ev i y D.Q) := by
  have hs := D.shift_equation i h hf g hg ha y
  simp only [normalized,map_add,Curve.coboundary] at hs
  rw [Curve.coboundary] at hα
  have he := congrArg g.val hα
  rw [map_sub,map_pow] at he
  rw [Curve.coboundary,add_pow_char,sub_pow_char]
  linear_combination -hs + he - hα

local notation "O" => ringOfIntegers k⸨X⸩

/-- Both the chart coordinate and the AS translation after extraction
of the constant extend to the integral model. -/
def Extends (A : Sheet L) (g : W k⸨X⸩) (hg : D.Stable i g) : Prop :=
  IsIntegral O (D.offset i g) ∧ IsIntegral O (D.ratio i g) ∧
  IsIntegral O (D.ratio i g)⁻¹ ∧
  (∀ y : D.tube i, D.ev i (D.move i g hg y) (chartX L) =
    D.offset i g + D.ratio i g * g.val (D.ev i y (chartX L))) ∧
  ∀ α, Curve.coboundary α = i D.κ →
    IsIntegral O (D.intercept i A g α) ∧ IsIntegral O (D.slope i A g) ∧
    ∀ y : D.tube i,
      g.val α - α + D.shift i A g hg y =
        D.intercept i A g α + D.slope i A g * g.val (D.ev i y (chartX L)) +
        g.val (D.ev i y A.w) - D.ev i (D.move i g hg y) A.w ∧
      Curve.coboundary (g.val α - α + D.shift i A g hg y) =
        D.ev i (D.move i g hg y) D.Q - g.val (D.ev i y D.Q)

omit [CharP k 3] in
private theorem conjugate_integral {v : Ω k} (hv : IsIntegral O v) : IsIntegral O (g.val v) :=
  hv.map (g.val.toAlgHom.restrictScalars O)

theorem extends_action (h : D.good) (hf : D.fits S A) (ha : D.Preserves i A g hg) :
    D.Extends i A g hg := by
  have hr : i D.r ≠ 0 := (map_ne_zero i).mpr h.1
  refine ⟨?_,integral_conjugate_div _ g.val _ hr,?_,D.move_coordinate i g hg h,?_⟩
  · have he := D.ev_integral i (D.move i g hg (D.point i 0 h isIntegral_zero)) (chartX L)
    rwa [D.move_coordinate i g hg h,point_X,map_zero,mul_zero,add_zero] at he
  · have he := integral_conjugate_div _ g.val.symm _ ((map_ne_zero_iff g.val
      g.val.injective).mpr hr)
    rwa [AlgEquiv.symm_apply_apply,← inv_div,← ratio] at he
  intro α hα
  have he (y : D.tube i) :
      IsIntegral O (D.intercept i A g α + D.slope i A g * g.val (D.ev i y (chartX L))) := by
    have hi : IsIntegral O (g.val α - α + D.shift i A g hg y) := by
      apply as_integral
      rw [D.reduced_shift S i A g hg h hf ha α hα]
      exact (D.ev_integral i _ _).sub (conjugate_integral g (D.ev_integral i y _))
    rw [D.affine_shift i A g hg h] at hi
    have hi' := (hi.add (D.ev_integral i (D.move i g hg y) A.w)).sub
      (conjugate_integral g (D.ev_integral i y A.w))
    rwa [sub_add_cancel,add_sub_cancel_right] at hi'
  have h₀ := he (D.point i 0 h isIntegral_zero)
  rw [point_X,map_zero,mul_zero,add_zero] at h₀
  have h₁ := he (D.point i 1 h isIntegral_one)
  rw [point_X,map_one,mul_one] at h₁
  refine ⟨h₀,?_,fun y => ⟨D.affine_shift i A g hg h α y,
    D.reduced_shift S i A g hg h hf ha α hα y⟩⟩
  simpa only [add_sub_cancel_left] using h₁.sub h₀

end Frame

end
end GL3LLC.Fourier.Component
