import GL3LLC.ManuscriptLocalProofs
import GL3LLC.ManuscriptFourierArguments
import GL3LLC.ManuscriptAdicFamilies
import GL3LLC.ManuscriptFourierDescent
import GL3LLC.ManuscriptMixedProofs
import GL3LLC.ManuscriptFractionalIdeals
import GL3LLC.ManuscriptHomogeneousBlocks
import GL3LLC.ManuscriptFourierProof

/-!
# Propagation of the manuscript arguments

This module keeps the original declarations. It combines the direct large
comparison with the degree-thirteen descent and inserts the alternate
proofs into the existing Fourier construction of the correspondence.
It also propagates the fractional ideal proof through regular compact
induction and counting. Theorem statements and transitive axiom lists
are checked separately in GL3LLC.ManuscriptAlignment.

The substitution is restricted to previously checked theorems of the
same type. The kernel checks the dependent declarations again. Existing
external declarations retain their original types. In particular the
type of Fourier.Component.Classical.finite_projection mentions
Cover.presents, hence the original raw and its induction proof.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Aligned
open AffineEtale RankThree GodementJacquet Section17Supercuspidal CompactInducedLine
open WittPolar LaurentEmbedding LaurentEmbedding.Extension

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

variable (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
  (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
  (ht : CubicAdapted T hT h3 m β ξ I χ)

include ht

theorem laurent_comparison :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hs).cls (parameter m hp c Γ hΓ).cls :=
  ManuscriptDescent.laurent_comparison ManuscriptFourier.specialize_deformation
    T hT h3 m hp c β hprod ξ I χ ht

/-- All character twists and complex arguments, including the
change of additive character and both standard L-factors. -/
theorem equal_characteristic_comparison :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      let R := parameter m hp c Γ hΓ
      let a := (model I χ hs).cls
      LocalWeil.Irreducible k⸨X⸩ R.rep ∧ Module.finrank ℂ R.rep = 3 ∧
      R.det = scalarLine T hT ξ ∧ a.Scalar (scalarLine T hT ξ) ∧
      (∀ ψ : LocalAddCharData k⸨X⸩, StandardMatch ψ a R.cls) ∧
      ∀ (ν : ContinuousQuasiChar k⸨X⸩) (Φ : LocalWeil.W k⸨X⸩) (s : ℂ),
        (R.cls.twist ν).standardL Φ s = 1 ∧ (a.twist ν).standardL s = 1 :=
  ManuscriptDescent.equal_characteristic_comparison ManuscriptFourier.specialize_deformation
    T hT h3 m hp c β hprod ξ I χ ht

end
end GL3LLC.Fourier.Aligned

namespace GL3LLC.Aligned

open Section17Supercuspidal Section17ClassicalDepth CompactLineCriterion IwahoriUnits

/-- Use the type on the original stratum for the fixed vector, then
pass to the adapted stratum for the model with its unique character. -/
theorem minimal_cubic_types (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GodementJacquet.Group3 F) V) (ψ : LocalAddCharData F)
    (hψ : ψ.conductor = -1) (m : ℕ) (hρ : IsSupercuspidal ρ)
    (hchar : residueCharacteristic F = 3) (hsw : swanConductor F ρ = m) (hp : ¬3 ∣ m) :
    (∃ D : CubicParameter F m, D.Minimal ∧ D.IsAdapted ψ ∧ Occurs ρ D.H D.θ ∧
      ∃! ξ : ContinuousQuasiChar D.E, D.Model ψ ρ ξ) ∧
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ U F ((m : ℤ) + 1) (by omega), ρ g v = v := by
  obtain ⟨⟨A,_,hs,ho,_⟩,hv⟩ :=
    ManuscriptLocalProofs.minimal_cubic_types (m := m) (by omega) ψ hψ ρ hρ hsw hp
  obtain ⟨D,_,had,hoc,hmodel⟩ := A.adapted_model ψ hψ hchar hp hs ρ hρ ho
  exact ⟨⟨D,D.minimal hp,had,hoc,hmodel⟩,hv⟩

/-- Same comparison with the separability assumptions in their
original argument positions. -/
theorem deep (F E : Type) [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
  [ValuativeExtension F E] [Module.Finite F E] (hdeg : Module.finrank F E = 3)
  (hres : residueDegree F E = 1) (pi : (ringOfIntegers E))
  (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) (ψ : LocalAddCharData F)
  (hψ : ψ.conductor = -1) (m : ℕ) (β : E) (hβ : (ord E) β = -((m : ℤ) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (GodementJacquet.Group3 F)) (χ : I →* ℂˣ)
  (htype : AutomorphicCubic.Adapted F E hdeg hres pi hpi ψ m β ξ I χ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GodementJacquet.Group3 F) V) (hind : CompactInducedLine.IsInduced I χ ρ)
  (hchar : residueCharacteristic F = 3) (hp : ¬3 ∣ m) [Algebra.IsSeparable F E]
  [IsTopologicalRing F] [IsModuleTopology F E] (w : ℕ) (hdeep : 3 * w < m)
  (hderiv : (ord E) ((Polynomial.aeval (pi : E)) (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2 : ℤ) : WithTop ℤ))
  (hξ :
    ∀ u ∈ unitFiltration E ((m + 1 - w) / 2),
      ξ u = (ArtinTraceCharacter.traceAddCharData F E ψ).character (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) :
  IsMultiplicativeConductor E ξ (m - w + 1) ∧
    CubicComparison.Matches F E ψ m ξ ρ (CubicWeil.sigma F E ξ) :=
  ManuscriptLocalProofs.deep F E hdeg hres pi hpi ψ hψ m β hβ ξ I χ htype ρ hind hchar hp
    w hdeep hderiv hξ

/-- Put d = w + 2 in the scaled integral basis calculation. -/
theorem ord_derivative (F E : Type) [Field F] [Field E] [Algebra F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension F E] (hdeg : Module.finrank F E = 3)
  (hres : residueDegree F E = 1) (w : ℕ) (pi : (ringOfIntegers E))
  (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (hderiv : (ord E) ((Polynomial.aeval (pi : E)) (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2 : ℤ) : WithTop ℤ))
  (m : ℕ) (hprime : ¬3 ∣ m) (β : E) (hβ : (ord E) β = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
  (ord E) ((Polynomial.aeval β) (Polynomial.derivative (minpoly F β))) = (((w : ℤ) - 2 * m : ℤ) : WithTop ℤ) := by
  simpa only [add_sub_cancel_right] using
    ManuscriptMixed.ord_derivative F E hdeg hres m hprime β hβ pi hpi ((w:ℤ)+2) hderiv

end GL3LLC.Aligned

namespace GL3LLC.Aligned
open WittPolar

/-- The standard representative for use directly in the parameter,
matrix transfer and the small-conductor restrictions. -/
theorem standard_representative {k : Type} [Field k] [Finite k] [CharP k 3]
    (χ : ContinuousQuasiChar k⸨X⸩) :
    ∃! a : WittPolar.Vector k (sw χ), Standard a ∧ Fil (sw χ) a ∧ Represents a χ := by
  obtain ⟨a,τ,ha,hf,_,ht,he,_⟩ := ManuscriptFourier.polar_decomposition χ
  have hr : Represents a χ := by
    apply (represents_iff _ _).mpr
    intro u hu
    exact (congrArg (fun v : ContinuousQuasiChar k⸨X⸩ => v u) he).trans (by
      simp [ht u hu])
  refine ⟨a,⟨ha,hf,hr⟩,?_⟩
  rintro b ⟨hb,_,hr'⟩
  exact standard_separates b a hb ha fun x hx =>
    ((represents_iff _ _).mp hr' x hx).symm.trans ((represents_iff _ _).mp hr x hx)

end GL3LLC.Aligned

namespace GL3LLC.ManuscriptAlignment
open Lean

/-- Visit just those project declarations which depend on a replacement.
Record them after their dependencies. -/
private partial def visit (src : NameMap Name) (n : Name) :
    StateT (NameMap Bool × Array Name) CoreM Bool := do
  if !((`GL3LLC).isPrefixOf n || (`_private.GL3LLC).isPrefixOf n) then return false
  if let some b := (← get).1.find? n then return b
  modify fun s => (s.1.insert n false,s.2)
  if let some alt := src.find? n then
    discard <| visit src alt
    modify fun s => (s.1.insert n true,s.2)
    return true
  let info ← getConstInfo n
  unless info.isTheorem || info.isDefinition do return false
  let mut used := false
  for k in info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
    if ← visit src k then used := true
  if used then modify fun s => (s.1.insert n true,s.2.push n)
  return used

/-- The kernel checks each substituted proof or safe definition. Axiom
declarations are never generated. The original declarations stay in place. -/
private def verify (pairs : List (Name × Name)) (roots : List Name) : CoreM Unit := do
  for (old, alt) in pairs do
    unless (← getConstInfo old).isTheorem && (← getConstInfo alt).isTheorem do
      throwError "Expected theorem replacement at {old}"
  let src := pairs.foldl (fun (s : NameMap Name) p => s.insert p.1 p.2) {}
  let (_, (_,order)) ← (do
    for n in roots do discard <| visit src n).run ({}, #[])
  let mut names : NameMap Name := {}
  for old in order do
    let name := (`GL3LLC.ManuscriptAlignment.Checked).append (old.replacePrefix `GL3LLC .anonymous)
    let rename := fun (e : Expr) => e.replace fun
      | .const n us =>
        let n' := (src.find? n).getD n
        if let some m := names.find? n' then some (mkConst m us)
        else if n' != n then some (mkConst n' us)
        else none
      | _ => none
    let ci ← getConstInfo old
    let type := rename ci.type
    let levelParams := ci.levelParams
    match ci with
    | .thmInfo t =>
      addDecl (.thmDecl {name, type, levelParams, value := rename t.value})
    | .defnInfo d =>
      unless d.safety == .safe do throwError "Unexpected definition {old}"
      addDecl (.defnDecl {
        name, type, levelParams, value := rename d.value, hints := d.hints, safety := .safe })
    | _ => throwError "Expected a proof or definition at {old}"
    names := names.insert old name
  logInfo m!"Kernel checked {order.size} declarations by proof substitution"

open Elab.Command in
set_option maxHeartbeats 0 in
run_cmd liftCoreM do
  verify [
    (``GL3LLC.WittPolar.polar_decomposition, ``GL3LLC.ManuscriptFourier.polar_decomposition),
    (``GL3LLC.WittPolar.quadratic_unit, ``GL3LLC.ManuscriptFourier.quadratic_unit),
    (``GL3LLC.Fourier.tame_induction, ``GL3LLC.ManuscriptFourier.tame_induction),
    (``GL3LLC.Fourier.specialize_deformation, ``GL3LLC.ManuscriptFourier.specialize_deformation),
    (``GL3LLC.Fourier.unified_large_conductor_comparison, ``GL3LLC.ManuscriptFourier.unified_large_conductor_comparison),
    (``GL3LLC.Fourier.laurent_comparison, ``GL3LLC.Fourier.Aligned.laurent_comparison),
    (``GL3LLC.Fourier.equal_characteristic_comparison, ``GL3LLC.Fourier.Aligned.equal_characteristic_comparison),
    (``GL3LLC.Fourier.tame_descent, ``GL3LLC.Fourier.ManuscriptDescent.tame_descent),
    (``GL3LLC.Fourier.comparison_reduction, ``GL3LLC.Fourier.ManuscriptDescent.comparison_reduction),
    (``GL3LLC.CubicParameter.mixed_depressed, ``GL3LLC.ManuscriptMixed.mixed_depressed),
    (``GL3LLC.SelfTwist.invariant_line_of_permuted, ``GL3LLC.ManuscriptMixed.invariant_line_of_permuted),
    (``GL3LLC.BoundaryQuarticFrobenius.factorization, ``GL3LLC.ManuscriptMixed.Quartic.factorization),
    (``GL3LLC.IwahoriNormalizer.automorphic_normalized_count, ``GL3LLC.IwahoriNormalizer.Manuscript.automorphic_normalized_count),
    (``GL3LLC.CubicParameter.minimal_cubic_types, ``GL3LLC.Aligned.minimal_cubic_types),
    (``GL3LLC.CubicComparison.deep, ``GL3LLC.Aligned.deep),
    (``GL3LLC.MinimalCubicDerivative.ord_derivative, ``GL3LLC.Aligned.ord_derivative),
    (``GL3LLC.ManuscriptProof.Fourier.laurent_comparison, ``GL3LLC.Fourier.Aligned.laurent_comparison),
    (``GL3LLC.ManuscriptProof.Fourier.equal_characteristic_comparison, ``GL3LLC.Fourier.Aligned.equal_characteristic_comparison),
    (``GL3LLC.WittPolar.standard_representative, ``GL3LLC.Aligned.standard_representative),
    (``GL3LLC.IwahoriNormalizer.shift_charpoly_irreducible, ``GL3LLC.IwahoriNormalizer.Fractional.shift_charpoly_irreducible),
    (``GL3LLC.IwahoriNormalizer.Manuscript.common_shift, ``GL3LLC.IwahoriNormalizer.Fractional.common_shift)] [
    ``GL3LLC.Fourier.basic_properties,
    ``GL3LLC.ManuscriptFourier.unified_large_conductor_comparison,
    ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5,
    ``GL3LLC.Fourier.Aligned.equal_characteristic_comparison,
    ``GL3LLC.ManuscriptProof.Full.full_GL3_correspondence,
    ``GL3LLC.ManuscriptProof.Full.LL_nonsupercuspidal,
    ``GL3LLC.IwahoriNormalizer.Manuscript.regularEquiv,
    ``GL3LLC.IwahoriNormalizer.Manuscript.automorphic_normalized_count,
    ``GL3LLC.IwahoriNormalizer.Manuscript.regular_common]

end GL3LLC.ManuscriptAlignment
