import GL3LLC.FourierSheetProjection
import GL3LLC.FourierIntegralTransport
import GL3LLC.FourierAffineCohomology

/-!
# Nearby cycles on an affine chart of a modified trait

The ambient group is at y=0 after finite direct image in the source.
The open in the modification is on the y-line. Its coefficients still
include *all* sheets. The finite direct-image projector is a separate
operation on this open. No clean comparison, rank or stability of a
component is assumed.

All geometric vector spaces use the same coefficient comparison as
the local Fourier transform. For the normalized summand fix geometric
bases of the two extracted lines once per frame, independent of sheet.
Their actions are retained in transport.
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

open LocalWeil

/-- Maps for the entire direct image on the open affine line. -/
structure Window (V : FDRep ℂ (W k⸨X⸩)) where
  H : Groups
  extend : H.compact 1 →ₗ[ℂ] V
  read : V →ₗ[ℂ] H.ordinary
  transport : W k⸨X⸩ → Module.End ℂ (H.compact 1)

/-- Maps induced by inclusion and projection of a direct summand. -/
structure Factors (G H : Groups) where
  into : G.compact 1 →ₗ[ℂ] H.compact 1
  out : H.ordinary →ₗ[ℂ] G.ordinary

variable [CharP (ResidueField L) 3]

def Frame.reduction (D : Frame L) := Classical.affineLine D.residual

namespace Classical

/-- Geometric R¹Ψ at the source point y=0 of the direct image from
vⁿ=T(y), with extension by zero at horizontal poles. Coefficients
are the tame line and AS(f(y) + v B(y) / π^level). -/
axiom nearby {k : Type} [Field k] [Finite k] [CharP k 3]
    (S : Cover k) (τ : ContinuousQuasiChar k⸨X⸩) : FDRep ℂ (W k⸨X⸩)

/-- Proper base change for finite source maps and the projection
formula, in the local Fourier definition of Laumon, §2.4.2.
The target substitution is a restriction of the Weil action. -/
axiom finite_projection {R : FDRep ℂ (W k⸨X⸩)} (h : S.presents τ R)
    (hχ : IsCharacter (last 0 S.f.origin) (asChar k S.f.origin)) :
    Nonempty (nearby S τ ≅ R)

/-- The two adjunction maps on an open chart of the exceptional
fiber. Transport is used only when the chart is preserved.
The exceptional curve is proper. The open affine chart need not be. -/
axiom window {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L]
    [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]
    (D : Frame L) (i : L →ₐ[k⸨X⸩] Ω k) : Window (nearby S τ)

/-- j* j! = id for an open immersion, followed by forgetting supports. -/
axiom adjunction (hs : S.defined) (ht : QuasiCharTrivialOnUnitFiltration _ τ 1)
    (hd : D.good) :
    let J := window S τ D i
    J.read.comp J.extend = J.H.can

/-- Restricting extension by zero from a disjoint translate. -/
axiom empty_support (hs : S.defined) (ht : QuasiCharTrivialOnUnitFiltration _ τ 1)
    (hd : D.good) (g : W k⸨X⸩) (he : D.Separate i g) :
    let J := window S τ D i
    J.read.comp (((nearby S τ).ρ g).comp J.extend) = 0

/-- Naturality of extension by zero for the Galois action. -/
axiom extend_natural (hs : S.defined) (ht : QuasiCharTrivialOnUnitFiltration _ τ 1)
    (hd : D.good) (g : W k⸨X⸩) (hg : D.SameChart i g) :
    let J := window S τ D i
    ((nearby S τ).ρ g).comp J.extend = J.extend.comp (J.transport g)

/-- Compact and ordinary maps on the finite direct image induced by
a sheet with AS translation, using smooth base change for its lisse
model. -/
axiom factors (A : Sheet L) : Factors D.reduction (window S τ D i).H

/-- Projection after inclusion of the direct summand is the identity.
The compact-support map is natural in the coefficients. -/
axiom direct_sum (hs : S.defined) (ht : QuasiCharTrivialOnUnitFiltration _ τ 1)
    (hd : D.good) (hf : D.Summand S A) :
    let F := factors S τ D i A
    F.out.comp ((window S τ D i).H.can.comp F.into) = D.reduction.can

/-- Transport in the normalized torsor, with the tame line on y.
The function is the translation in AS coordinates covering g.
Used only on actual isomorphisms of the torsor. -/
axiom transport (τ : ContinuousQuasiChar k⸨X⸩) {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L] [CharP (ResidueField L) 3]
    (D : Frame L) (i : L →ₐ[k⸨X⸩] Ω k) (g : W k⸨X⸩) (z : D.tube i → Ω k) :
    Module.End ℂ (D.reduction.compact 1)

/-- Functoriality of finite direct image, nearby cycles and smooth
base change under a change of coordinates of the given sheet. -/
axiom summand_natural (hs : S.defined) (ht : QuasiCharTrivialOnUnitFiltration _ τ 1)
    (hd : D.good) (hf : D.Summand S A) (g : W k⸨X⸩) (hg : D.Stable i g)
    (hmodel : D.SameChart i g) (ha : D.Preserves i A g hg)
    (hα : ∃ α, Curve.coboundary α = i D.κ) (he : D.Extends i A g hg)
    (hY : ∀ y : D.tube i, ∀ Y : Ω k, Curve.coboundary Y = D.normalized i y →
      Curve.coboundary (g.val Y + D.shift i A g hg y) = D.normalized i (D.move i g hg y)) :
    let F := factors S τ D i A
    ((window S τ D i).transport g).comp F.into =
      F.into.comp (transport τ D i g (D.shift i A g hg))

end Classical

end
end GL3LLC.Fourier.Component
