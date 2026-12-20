import GL3LLC.FourierLocalSource

/-!
# Presentations on a smooth open component

A frame fixes a blowup coordinate, the principal unit in the source,
the base constant and the integral residual equation. Each sheet
specifies a source section and a translation of the AS coordinate.
The disk and evaluation map are independent of the sheet.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier Polynomial
namespace GL3LLC.Fourier.Component
open WittPolar LaurentEmbedding TamePower Quartic CategoryTheory
noncomputable section

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

structure Frame (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] where
  b : ringOfIntegers L
  r : ringOfIntegers L
  u : ringOfIntegers L
  δ : Chart L
  κ : L
  Q : Chart L

structure Sheet (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] where
  d : L
  root : Chart L
  l : L
  w : Chart L

namespace Frame

variable (D : Frame L)

def residual := specialFiber L (Ideal.Quotient.mk (small L) D.Q)

def good : Prop :=
  (D.r : L) ≠ 0 ∧ (D.u : L) ≠ 0 ∧
  D.b ∈ IsLocalRing.maximalIdeal (ringOfIntegers L) ∧
  D.r ∈ IsLocalRing.maximalIdeal (ringOfIntegers L) ∧
  Algebra.Smooth (ringOfIntegers L) (blowupChart L D.b D.r) ∧
  specialFiber L (Ideal.Quotient.mk (small L) (coordinate L D.b D.r)) = 0 ∧
  coordinate L D.b D.r = chartC L D.u * (1+D.δ) ∧ D.δ ∈ small L ∧
  ∀ n : ℕ, 0 < n → ¬ 3 ∣ n →
    ∃! v : Chart L, v ^ n = 1+D.δ ∧ v-1 ∈ small L

variable {k : Type} [Field k] [Algebra k⸨X⸩ L]

/-- A whole branch of the generic completed chart, including the
change of AS coordinate. These equations are tested over arbitrary
fields and include all nonvanishing conditions. -/
def fits (S : Cover k) (A : Sheet L) : Prop :=
  A.d ≠ 0 ∧ A.root - 1 ∈ small L ∧
  ∀ (E : Type) [Field E] [CharP E 3] (j : L →+* E) (e : Chart L →+* E),
    (∀ b : ringOfIntegers L, e (chartC L b) = j b) →
    let y := e (coordinate L D.b D.r)
    let v := j A.d * e A.root
    let ι := j.comp ((algebraMap k⸨X⸩ L).comp HahnSeries.C)
    S.regular ι y v ∧
    S.phase ι (j (target k L)) y v = j D.κ + e D.Q +
      Curve.coboundary (j A.l * e (chartX L) + e A.w)

variable (i : L →ₐ[k⸨X⸩] Ω k)

def tube := disk k⸨X⸩ (i D.b) (i D.r)

variable [Finite k]

def Stable (g : LocalWeil.W k⸨X⸩) : Prop := g.val '' D.tube i = D.tube i

def move (g : LocalWeil.W k⸨X⸩) (hg : D.Stable i g) (y : D.tube i) : D.tube i :=
  ⟨g.val y, show g.val y ∈ D.tube i from
    (show g.val '' D.tube i ⊆ D.tube i from hg.le) ⟨y,y.property,rfl⟩⟩

variable [CharP k 3] [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]

def ev (y : D.tube i) : Chart L →+* Ω k :=
  (chart_evaluation k⸨X⸩ L i _ y.property).choose

theorem ev_spec (y : D.tube i) :
    (∀ b : ringOfIntegers L, D.ev i y (chartC L b) = i b) ∧
      D.ev i y (chartX L) = (y.val - i D.b) / i D.r ∧
      ∀ r ∈ small L, Positive k⸨X⸩ (D.ev i y r) :=
  (chart_evaluation k⸨X⸩ L i _ y.property).choose_spec

theorem ev_coordinate (h : D.good) (y : D.tube i) :
    D.ev i y (coordinate L D.b D.r) = y := by
  obtain ⟨he,ht,_⟩ := D.ev_spec i y
  rw [coordinate,map_add,map_mul,he,he,ht,mul_div_cancel₀ _ ((map_ne_zero i).mpr h.1),
    add_sub_cancel]

def lift (A : Sheet L) (y : D.tube i) := i A.d * D.ev i y A.root

def correction (A : Sheet L) (y : D.tube i) :=
  i A.l * D.ev i y (chartX L) + D.ev i y A.w

def normalized (y : D.tube i) := i D.κ + D.ev i y D.Q

/-- The action on the translated AS variable Y - B(y) has additive
part g(B(y)) - B(g(y)). -/
def shift (A : Sheet L) (g : LocalWeil.W k⸨X⸩) (hg : D.Stable i g) (y : D.tube i) :=
  g.val (D.correction i A y) - D.correction i A (D.move i g hg y)

def Preserves (A : Sheet L) (g : LocalWeil.W k⸨X⸩) (hg : D.Stable i g) : Prop :=
  ∀ y : D.tube i, D.lift i A (D.move i g hg y) = g.val (D.lift i A y)

def coeff (k : Type) [Field k] : k →+* Ω k :=
  (algebraMap k⸨X⸩ (Ω k)).comp HahnSeries.C

theorem evaluation {S : Cover k} {A : Sheet L} (h : D.good) (hf : D.fits S A)
    (y : D.tube i) :
    S.regular (coeff k) y.val (D.lift i A y) ∧
    S.phase (coeff k) (target k _) y.val (D.lift i A y) =
      D.normalized i y + Curve.coboundary (D.correction i A y) := by
  have hh := hf.2.2 (Ω k) i.toRingHom (D.ev i y) (D.ev_spec i y).1
  have hc : i.toRingHom.comp ((algebraMap k⸨X⸩ L).comp HahnSeries.C) = coeff k :=
    RingHom.ext fun x => i.commutes (HahnSeries.C x)
  dsimp only at hh
  rw [D.ev_coordinate i h, hc, show i.toRingHom (target k L) = target k _ from
    i.commutes _] at hh
  exact hh

omit [CharP k 3] in
theorem conjugate (S : Cover k) (g : LocalWeil.W k⸨X⸩) (y v : Ω k) :
    g.val (S.phase (coeff k) (target k _) y v) =
      S.phase (coeff k) (target k _) (g.val y) (g.val v) := by
  have hc : g.val.toRingEquiv.toRingHom.comp (coeff k) = coeff k :=
    RingHom.ext fun x => g.val.commutes (HahnSeries.C x)
  have hp (p : k[X]) :
      g.val (p.eval₂ (coeff k) y) = p.eval₂ (coeff k) (g.val y) := by
    change g.val.toRingEquiv.toRingHom _ = _
    rw [Polynomial.hom_eval₂,hc]
    rfl
  simp only [Cover.phase,Formula.value,target,map_add,map_div₀,map_mul,map_pow,
    AlgEquiv.commutes,hp]

theorem shift_equation {S : Cover k} {A : Sheet L} (h : D.good) (hf : D.fits S A)
    (g : LocalWeil.W k⸨X⸩) (hg : D.Stable i g) (ha : D.Preserves i A g hg)
    (y : D.tube i) :
    D.normalized i (D.move i g hg y) = g.val (D.normalized i y) +
      Curve.coboundary (D.shift i A g hg y) := by
  have hs := congrArg g.val (D.evaluation i h hf y).2
  rw [conjugate,← ha y,← show (D.move i g hg y).val = g.val y.val from rfl,
    (D.evaluation i h hf _).2] at hs
  simp only [Curve.coboundary,map_add,map_sub,map_pow] at hs
  rw [shift,Curve.coboundary,sub_pow_char]
  linear_combination hs

/-- Conjugation on the original Artin–Schreier torsor followed by the
coordinate change, expressed in the translated coordinate. -/
theorem action_on_cover {S : Cover k} {A : Sheet L} (h : D.good) (hf : D.fits S A)
    (g : LocalWeil.W k⸨X⸩) (hg : D.Stable i g) (ha : D.Preserves i A g hg)
    (y : D.tube i) (Y : Ω k) (hy : Curve.coboundary Y = D.normalized i y) :
    Curve.coboundary (g.val Y + D.shift i A g hg y) = D.normalized i (D.move i g hg y) := by
  rw [D.shift_equation i h hf g hg ha,← hy,Curve.coboundary,add_pow_char,Curve.coboundary,
    Curve.coboundary,map_sub,map_pow]
  ring

end Frame

end
end GL3LLC.Fourier.Component
