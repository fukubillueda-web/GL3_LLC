import GL3LLC.FourierSourcePhases

/-!
# The common quartic chart with arithmetic constants

The chart functions and both coboundaries are exhibited on a single
finite extension. The parameter on the upper source is the target
uniformizer multiplied by the root through one. Translation through
the positive root leaves the extracted constant unchanged.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Quartic
open WittPolar LaurentEmbedding TamePower HahnSeries
noncomputable section


open Curve

variable {T : Type} [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] {F : Type} [Field F] {m a M n : ℕ}
  {A d c t u : T} {D : ChartData T}

/-- The equations are on the entire generic chart, with two specified
Artin–Schreier trivializations. -/
def CommonChart (m a : ℕ) (A d c t u : T) (D : ChartData T) : Prop :=
  D.ρ - 1 ∈ small T ∧ D.z ∈ small T ∧ D.w ∈ small T ∧
  d / u * D.s ^ 2 ∈ ringOfIntegers T ∧
  ∀ (F : Type) [Field F] [CharP F 3] (i : T →+* F) (e : Chart T →+* F),
    (∀ b : ringOfIntegers T, e (chartC T b) = i b) →
    let Z := e (chartX T)
    let y := i u * (1 + (i D.x + i D.s * Z))
    let b := i D.l * Z + e D.w
    let P := i D.κ + Z^4 + i (d / u * D.s^2) * Z^2
    y ≠ 0 ∧ Curve.critical m (i A) (i d) y ≠ 0 ∧
      time m (i A) (i d) (i c) y = i t * e D.ρ ^ a ∧
      Curve.lower m (i A) (i d) (i c) (i t) y = P + coboundary b ∧
      upper m (i A) (i d) y (e D.ρ) = P + coboundary (b - e D.z)

theorem Reduced.small_roots (h : Reduced M m n A d D) :
    D.ρ - 1 ∈ small T ∧ D.z ∈ small T := by
  obtain ⟨_,_,_,_,_,h',_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb⟩ := h'
  exact ⟨hb.rho_small,hb.section_small⟩

theorem Reduced.common (h : Reduced M m n (A/u^m) (d/u) D)
    (hm : (m = 1 ∧ d = 0) ∨ m = 2)
    (hu : u ≠ 0) (ht : t ≠ 0) (hb : Curve.critical m A d u ≠ 0)
    (he : monomial m c u = t * Curve.critical m A d u) :
    CommonChart m (3*n+1) A d c t u D := by
  obtain ⟨hr,hz⟩ := h.small_roots
  obtain ⟨_,_,_,hq,hw,hb',hf⟩ := h
  refine ⟨hr,hz,hw,hq,?_⟩
  intro F _ _ i e hi
  let Z := e (chartX T)
  let X := i D.x + i D.s * Z
  have hiu := (map_ne_zero i).mpr hu
  have hit := (map_ne_zero i).mpr ht
  have hci : i (-(A/u^m) + d/u) = Curve.critical m (i A) (i d) (i u) := by
    rw [Curve.critical,map_add,map_neg,map_div₀,map_div₀,map_pow]
  have hbi : Curve.critical m (i A) (i d) (i u) ≠ 0 := by
    rw [← hci]
    exact (map_ne_zero i).mpr hb
  have hei : monomial m (i c) (i u) = i t * Curve.critical m (i A) (i d) (i u) := by
    rw [← hci,← map_mul]
    change _ = i (t * Curve.critical m A d u)
    rw [← he,monomial,monomial,map_mul,map_pow]
  have hmi : (m = 1 ∧ i d = 0) ∨ m = 2 := hm.imp_left (fun p => ⟨p.1,by rw [p.2,map_zero]⟩)
  obtain ⟨hx,hv,hρ,hs⟩ := hb'.generic_eval i e hi
  simp only [map_div₀,hci] at hv hρ hs
  obtain ⟨hc,he',htrans⟩ :=
    kernels (i A) (i d) (i c) (i t) (i u) X (e D.ρ) (e D.z) hmi hiu hit hbi hei hx hv hρ hs
  refine ⟨mul_ne_zero hiu hx,hc,he',?_,?_⟩
  · have hh := hf F i e hi
    rw [hci,map_div₀,map_div₀,map_pow] at hh
    rw [Curve.lower,polar_change,monomial_change,hei,mul_assoc,mul_div_cancel_left₀ _ hit,hh]
    rfl
  have hh := hf F i e hi
  rw [hci,map_div₀,map_div₀,map_pow] at hh
  change Curve.lower m (i A) (i d) (i c) (i t) (i u * (1 + X)) = _ at htrans
  rw [Curve.lower,polar_change,monomial_change,hei,mul_assoc,mul_div_cancel_left₀ _ hit] at htrans
  have hd := htrans.symm.trans hh
  rw [eq_sub_iff_add_eq.mpr hd,coboundary,coboundary,sub_pow_char]
  ring

end
end GL3LLC.Fourier.Quartic
