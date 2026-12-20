import GL3LLC.FourierDiskFrame
import GL3LLC.FourierProfileSource

/-!
# The common frame and its two source sheets

The two covers have the same residual quartic and constant term.
The graph determines the upper source root and the extra positive
translation uniquely at every point of the tube. Their equivariance
gives equality of the two additive shifts on the stabilizer.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Quartic

open Component LocalWeil

noncomputable section

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

def lowerSheet (D : ChartData L) : Sheet L := ⟨1, 1, D.l, D.w⟩

def upperSheet (k : Type) [Field k] [Algebra k⸨X⸩ L] (D : ChartData L) : Sheet L :=
  ⟨target k L, D.ρ, D.l, D.w - D.z⟩

namespace OnSource

variable {k : Type} [Field k] {m a : ℕ} {P : Profile k m} {c : kˣ}
  [Algebra k⸨X⸩ L] {u : L} {D : ChartData L} (h : OnSource P a c L u D)

include h in
private theorem common :
    CommonChart m a (scalar L (P.A : k)) (scalar L P.d) (scalar L (c : k))
      (target k L ^ a) u D :=
  h.2.2.2.2.2.2.2

/-- Integral quadratic coefficient on the common affine component. -/
def coeff : ringOfIntegers L :=
  ⟨scalar L P.d / u * D.s ^ 2, h.common.2.2.2.1⟩

def frame : Frame L where
  b := h.b
  r := h.r
  u := h.u₀
  δ := chartC L h.x₀ + chartC L h.s₀ * chartX L
  κ := D.κ
  Q := chartX L ^ 4 + chartC L h.coeff * chartX L ^ 2

theorem frame_good [CharP k 3] : h.frame.good :=
  ⟨h.r_ne_zero, h.2.1, h.b_mem, h.r_mem, h.smooth_chart, h.source_reduces_to_zero,
    h.coordinate_eq, h.coordinate_small, h.tame_root⟩

theorem frame_residual :
    h.frame.residual = Polynomial.X ^ 4 +
      Polynomial.C (residueMap L h.coeff) * Polynomial.X ^ 2 :=
  specialFiber_quartic L h.coeff

private theorem coordinate_eval {E : Type} [Field E] (j : L →+* E) (e : Chart L →+* E)
    (he : ∀ b : ringOfIntegers L, e (chartC L b) = j b) :
    e (coordinate L h.frame.b h.frame.r) =
      j u * (1 + (j D.x + j D.s * e (chartX L))) := by
  change e (coordinate L h.b h.r) = _
  rw [h.coordinate_eq, map_mul, map_add, map_one, map_add, map_mul, he, he, he,
    h.coe_u₀, h.coe_x₀, h.coe_s₀]

private theorem polynomial_eval {E : Type} [Field E] (j : L →+* E) (e : Chart L →+* E)
    (he : ∀ b : ringOfIntegers L, e (chartC L b) = j b) :
    j h.frame.κ + e h.frame.Q =
      j D.κ + e (chartX L)^4 + j (scalar L P.d / u * D.s ^ 2) * e (chartX L)^2 := by
  change j D.κ + e (chartX L ^ 4 + chartC L h.coeff * chartX L ^ 2) = _
  rw [map_add, map_mul, map_pow, map_pow, he, ← add_assoc]
  rfl

theorem down_fits : h.frame.fits (P.down a c) (lowerSheet D) := by
  refine ⟨one_ne_zero, by simp [lowerSheet], ?_⟩
  intro E _ _ j e he
  obtain ⟨hy, _, _, h₁, _⟩ := h.common.2.2.2.2 E j e he
  rw [map_pow] at h₁
  dsimp only [lowerSheet]
  rw [h.coordinate_eval j e he, h.polynomial_eval j e he, map_one, map_one, mul_one]
  obtain ⟨hr, hp⟩ := P.down_phase a c (j.comp ((algebraMap k⸨X⸩ L).comp HahnSeries.C))
    (j (target k L)) _ hy
  exact ⟨hr, hp.trans h₁⟩

theorem up_fits (ha : 0 < a) : h.frame.fits (P.up a c) (upperSheet k D) := by
  have ht : target k L ≠ 0 := (map_ne_zero _).mpr (parameterUnit k).ne_zero
  refine ⟨ht, h.common.1, ?_⟩
  intro E _ _ j e he
  obtain ⟨hy, hc, htime, _, h₂⟩ := h.common.2.2.2.2 E j e he
  rw [map_pow] at htime
  dsimp only [upperSheet]
  rw [h.coordinate_eval j e he, h.polynomial_eval j e he, map_sub, ← add_sub_assoc]
  obtain ⟨hr, hp⟩ := P.up_phase a c ha (j.comp ((algebraMap k⸨X⸩ L).comp HahnSeries.C))
    (j (target k L)) _ (e D.ρ) ((map_ne_zero j).mpr ht) hy hc htime
  exact ⟨hr, hp.trans h₂⟩

variable [Finite k] [CharP k 3] [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]
  (i : L →ₐ[k⸨X⸩] Ω k)

theorem frame_pair (ha : a ≡ 1 [MOD 3]) (y : h.frame.tube i) :
    P.sectionPair a c y = (h.frame.ev i y D.ρ, h.frame.ev i y D.z) := by
  obtain ⟨he, _, hs⟩ := h.frame.ev_spec i y
  have H := h.on_chart i (h.frame.ev i y) he hs
  have hv := h.coordinate_eval i.toRingHom (h.frame.ev i y) he
  rw [h.frame.ev_coordinate i h.frame_good] at hv
  rw [hv]
  exact H.pair ha

theorem frame_equivariant (ha : a ≡ 1 [MOD 3])
    (g : W k⸨X⸩) (hg : h.frame.Stable i g) (y : h.frame.tube i) :
    h.frame.ev i (h.frame.move i g hg y) D.ρ = g.val (h.frame.ev i y D.ρ) ∧
    h.frame.ev i (h.frame.move i g hg y) D.z = g.val (h.frame.ev i y D.z) := by
  have he := h.section_equivariant i ha g.val (y := y.val) y.property
  rw [← show (h.frame.move i g hg y).val = g.val y.val from rfl,
    h.frame_pair i ha, h.frame_pair i ha] at he
  exact Prod.mk.inj he

theorem down_preserves (g : W k⸨X⸩) (hg : h.frame.Stable i g) :
    h.frame.Preserves i (lowerSheet D) g hg := by
  intro y
  simp [Frame.lift, lowerSheet]

theorem up_preserves (ha : a ≡ 1 [MOD 3]) (g : W k⸨X⸩) (hg : h.frame.Stable i g) :
    h.frame.Preserves i (upperSheet k D) g hg := by
  intro y
  simp only [Frame.lift, upperSheet, (h.frame_equivariant i ha g hg y).1, target,
    map_mul, AlgHom.commutes, AlgEquiv.commutes]

theorem shift_eq (ha : a ≡ 1 [MOD 3]) (g : W k⸨X⸩) (hg : h.frame.Stable i g) :
    h.frame.shift i (lowerSheet D) g hg = h.frame.shift i (upperSheet k D) g hg := by
  funext y
  simp only [Frame.shift, Frame.correction, lowerSheet, upperSheet, map_sub, map_add,
    (h.frame_equivariant i ha g hg y).2]
  ring

end OnSource
end
end GL3LLC.Fourier.Quartic
