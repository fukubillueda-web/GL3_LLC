import GL3LLC.IwahoriDeterminantPhase
import GL3LLC.LaurentCubicBasis
import GL3LLC.WittStandard

/-!
# Uniform Swan bounds for the cubic Laurent norm

In the uniformizer basis, the first-order term of the determinant on
layer `3d+1` has depth at least `d+1`, and so does the nonlinear error.
This bounds the Swan conductor after pullback by the norm without
requiring separability of the cubic extension.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open LaurentEmbedding LaurentEmbedding.Extension WittPolar

/-- The norm sends the layer immediately beyond `3d` into the layer
immediately beyond `d` for any totally ramified cubic extension. -/
theorem cubic_norm_depth (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (d : ℕ) (u : Eˣ) (hu : u ∈ unitFiltration E (3*d+1)) :
    normUnits F E u ∈ unitFiltration F (d+1) := by
  obtain ⟨π, hπ, _⟩ :=
    exists_uniformizer_and_algebra_adjoin_eq_top_of_residueDegree_eq_one F E hres
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice] at hu
  have hx := (CubicIwahoriBasis.emb_mem_iff F E hdeg hres π hπ _ _).mpr hu
  have ht := IwahoriTraceDual.trace_mem F hx
  have he := IwahoriDeterminantPhase.nonlinear_error_mem F (by omega) hx
  have h := add_mem_lattice F (lattice_antitone F (m := ((d+1 : ℕ) : ℤ)) (by omega) he)
    (lattice_antitone F (by omega) ht)
  rw [map_sub, map_one, add_sub_cancel, CubicIwahoriBasis.det_emb] at h
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, coe_normUnits, norm_apply]
  convert h using 1
  ring

variable {k : Type} [Field k] [Finite k] (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)

theorem sw_le_iff_trivial (χ : ContinuousQuasiChar k⸨X⸩) (d : ℕ) :
    sw χ ≤ d ↔ QuasiCharTrivialOnUnitFiltration k⸨X⸩ χ (d+1) := by
  have h := (canonicalLocalQuasiCharData k⸨X⸩ χ).trivialOnUnitFiltration_iff (d+1)
  exact (show sw χ ≤ d ↔ (canonicalLocalQuasiCharData k⸨X⸩ χ).conductor ≤ d+1 by
    unfold sw; omega).trans h.symm

/-- Pullback along the norm, with the source of the Laurent substitution
written in its original coordinates. -/
noncomputable def normLine (ν : ContinuousQuasiChar k⸨X⸩) : ContinuousQuasiChar k⸨X⸩ :=
  ν.compNorm (S := Extension T hT)

theorem normLine_apply (ν : ContinuousQuasiChar k⸨X⸩) (u : k⸨X⸩ˣ) :
    normLine T hT ν u = ν (normUnits k⸨X⸩ (Extension T hT) u) := rfl

include h3

theorem norm_sw_le (ν : ContinuousQuasiChar k⸨X⸩) :
    sw (normLine T hT ν) ≤ 3 * sw ν := by
  apply (sw_le_iff_trivial _ _).mpr
  intro u hu
  exact (sw_le_iff_trivial ν _).mp (le_refl _) _
    (cubic_norm_depth k⸨X⸩ (Extension T hT) (cubic_degree T hT h3) (residue T hT) _ u hu)

theorem mul_norm_sw_le (ξ ν : ContinuousQuasiChar k⸨X⸩) (m : ℕ) (hξ : sw ξ ≤ m-1) :
    sw (ξ * normLine T hT ν) ≤ max (m-1) (3 * sw ν) := by
  apply (sw_le_iff_trivial _ _).mpr
  intro u hu
  rw [ContinuousMonoidHom.mul_apply,
    (sw_le_iff_trivial ξ _).mp hξ u (unitFiltration_antitone _ (by omega) hu),
    one_mul]
  exact (sw_le_iff_trivial _ _).mp (norm_sw_le T hT h3 ν) u
    (unitFiltration_antitone _ (by omega) hu)

end GL3LLC.Fourier
