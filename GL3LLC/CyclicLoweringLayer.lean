import GL3LLC.Section17FiniteCharacterExtension
import LanglandsFirstMainLemma.LocalField.MonogenicUniformizer

/-!
# Cancellation on a cyclic cubic layer above the break

The graded norm equivalence transports the inverse leading character to
the base. Extension to the full multiplicative group produces a cancelling
character. The equality of the full norm layers gives uniqueness on the
base layer without prescribing the character at larger depths.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CyclicLoweringLayer

variable (T M : Type) [Field T] [Field M]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra T M] [ValuativeExtension T M] [Module.Finite T M] [PrimeCyclicExtension T M]
  (hdeg : Module.finrank T M = 3) (hres : residueDegree T M = 1)
  (b : ℕ) (hb : PrimeCyclicExtension.IsLowerBreak T M b) (d : ℕ) (hd : b < d)
  (ξ : ContinuousQuasiChar M)

omit [PrimeCyclicExtension T M] in
include hres in
private theorem generator :
    ∃ π : ringOfIntegers M, (ValuativeRel.valuation M).IsUniformizer (π : M) ∧
      Algebra.adjoin (ringOfIntegers T) ({π} : Set (ringOfIntegers M)) = ⊤ := by
  obtain ⟨p, hp⟩ := exists_ord_eq M 1
  let π : ringOfIntegers M := ⟨p, (ord_nonneg_iff_mem_integer M p).mp (by rw [hp]; simp)⟩
  have hπ : (ValuativeRel.valuation M).IsUniformizer (π : M) :=
    (ord_eq_one_iff_isUniformizer M p).mp hp
  exact ⟨π, hπ, algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one T M hres π hπ⟩

private theorem depth {e b d : ℕ} (he : e = 3) (hd : b < d) :
    aboveBreakSourceDepth b e d = 3*d - 2*b := by
  rw [he, aboveBreakSourceDepth_eq b 3 hd.le]
  omega

include hdeg hres hb hd

/-- Above the break, the entire layer of base units is the norm image. -/
theorem norm_layer (u : Tˣ) :
    u ∈ unitFiltration T d ↔ ∃ x ∈ unitFiltration M (3*d - 2*b), normUnits T M x = u := by
  obtain ⟨π, hπ, hgen⟩ := generator T M hres
  rw [← depth hdeg hd]
  exact mem_unitFiltration_iff_exists_norm_aboveBreak T M hb hd hres π hπ hgen u

/-- A character of exact Swan conductor `d` cancels the given leading layer. -/
theorem cancel (hξ : IsMultiplicativeConductor M ξ (3*d - 2*b + 1)) :
    ∃ η : ContinuousQuasiChar T, IsMultiplicativeConductor T η (d + 1) ∧
      QuasiCharTrivialOnUnitFiltration M (ξ * η.compNorm) (3*d - 2*b) := by
  obtain ⟨π, hπ, hgen⟩ := generator T M hres
  rw [← depth hdeg hd] at hξ ⊢
  let N := normGradedAboveBreakEquiv T M hb hd hres π hπ hgen
  obtain ⟨ψ, hψ⟩ := leading_character_transport_cancels N ξ hξ.trivial
  have hne : ψ ≠ 1 := by
    intro he
    apply hξ.not_trivialOnPredecessor
    intro x hx
    have h := hψ ⟨x, hx⟩
    rw [leadingCharacter_mk, he, MonoidHom.one_apply, mul_one] at h
    exact h
  obtain ⟨η, hη, he⟩ :=
    Section17FiniteCharacterExtension.canonicalLeadingCharacterExtensionInput.extend d ψ hne
  refine ⟨η, hη, fun x hx => ?_⟩
  have h := hψ ⟨x, hx⟩
  unfold N at h
  rw [leadingCharacter_mk, normGradedAboveBreakEquiv_apply, normGradedAboveBreakCanonical_mk,
    ← he] at h
  exact h

variable (η η' : ContinuousQuasiChar T)
  (hc : QuasiCharTrivialOnUnitFiltration M (ξ * η.compNorm) (3*d - 2*b))

include hc in
/-- Cancellation determines the entire restriction to the base layer. -/
theorem unique (hc' : QuasiCharTrivialOnUnitFiltration M (ξ * η'.compNorm) (3*d - 2*b)) :
    ∀ u : Tˣ, u ∈ unitFiltration T d → η u = η' u := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := (norm_layer T M hdeg hres b hb d hd u).mp hu
  apply mul_left_cancel (a := ξ x)
  exact (hc x hx).trans (hc' x hx).symm

include hc in
/-- Any character agreeing on that layer gives the same cancellation. -/
theorem transfer (hagree : ∀ u : Tˣ, u ∈ unitFiltration T d → η u = η' u) :
    QuasiCharTrivialOnUnitFiltration M (ξ * η'.compNorm) (3*d - 2*b) := by
  intro x hx
  have hu := (norm_layer T M hdeg hres b hb d hd _).mpr ⟨x, hx, rfl⟩
  change ξ x * η' (normUnits T M x) = 1
  rw [← hagree _ hu]
  exact hc x hx

end GL3LLC.CyclicLoweringLayer
