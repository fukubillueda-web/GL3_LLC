import GL3LLC.BoundaryLinearInvariance
import GL3LLC.WeilTameExtension

/-!
# Extension of the matched induction from the tame splitting field

This specializes the simultaneous models and equivariance lemmas to
the norm-pulled character and the generator multiplied by the index.
The extension has the specified determinant on the whole Weil group.
-/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.CubicParameter

open LocalWeil CubicComparison GodementJacquet Section17Supercuspidal
open BoundaryTameBase BoundaryTraceNormalization BoundaryCompositum
open ArtinTraceCharacter Section17ClassicalDepth CompactInducedLine
open CubicResidueData AutomorphicCubic CubicInductionConstant
open BoundaryOcticPlane BoundaryTameSplittingCompletion2 BoundaryCharacterAction
open CategoryTheory

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A : CubicParameter F m)
  (T K : Type) [Field T] [Field K] [CharZero T]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra F T] [Algebra F K] [Algebra A.E K] [Algebra T K]
  [ValuativeExtension F T]
  [ValuativeExtension A.E K] [ValuativeExtension T K]
  [IsScalarTower F A.E K] [IsScalarTower F T K]
  [Module.Finite F T] [IsGalois F T] [Module.Finite A.E K] [Module.Finite T K]
  (ht : ¬ 3 ∣ Module.finrank F T) (hK : Module.finrank A.E K = Module.finrank F T)
  (he : ramificationIndex A.E K = ramificationIndex F T)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hp : ¬ 3 ∣ m)
  (had : A.IsAdapted ψ) (ξ : LocalQuasiCharData A.E)
  (ha : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ.character)
  (hc : ξ.conductor - 1 ≤ m/2)

local notation "eT" => ramificationIndex F T
local notation "ψT" => traceAddCharData F T ψ
local notation "βK" => algebraMap A.E K A.β
local notation "ξK" => (ContinuousQuasiChar.compNorm (R := A.E) (S := K) ξ.character)

variable (hdeg : Module.finrank T K = 3) (hres : residueDegree T K = 1)
  (hψ₀ : NormalizedPsi F ψ)
  (N s : F) (hA : A.Depressed N s)
  (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  [IsSplittingField F T (integralBoundaryOctic s N)] [CharP (ResidueField T) 3]
  (b : ℕ) (hb : ramificationIndex F T * m = 4*b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (e : ℤ) (he₀ : ord F (3:F) = (e:WithTop ℤ)) (hlt : (m:ℤ) < 6*e)

local notation "H₀" => BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ
local notation "S₀" => scaledS F T m N s hN hs ((ϖ:T)^b) H₀
local notation "B₀" => scaledB F T m N s hN hs ((ϖ:T)^b) H₀
local notation "ω" => ξ.character.toMonoidHom.comp (A.scalarUnits.comp (recMap F))

include ht hK he hψ hp had ha hc hψ₀ hA he₀ hlt in
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 3500 in
/-- Lemma linear-Galois-invariance on the actual tame compositum.
The compact induction and cyclic induction are retained so that both
twist calculations can be applied to this same extension. -/
theorem boundary_extension :
    ∃ (pi : ringOfIntegers K) (hpi : (ValuativeRel.valuation K).IsUniformizer (pi:K))
      (θ : simpleGroup T K hdeg hres pi hpi (4*b) →* ℂˣ)
      (I : Subgroup (Group3 T)) (κ : I →* ℂˣ) (φ : LocalAddCharData T)
      (D : CubicParameter T (4*b)) (χ : ContinuousQuasiChar D.E) (hgal : IsGalois T D.E)
      (R : FDRep ℂ (W F)),
      letI : Algebra.IsSeparable T D.E := hgal.1
      let τ := induced T D.E χ
      let C : CubicParameter T (4*b) :=
        .mk K hdeg hres pi hpi βK (hb ▸ A.pullback_order T K he) θ
      let π := rep I κ
      C.IsAdapted ψT ∧ C.Model ψT π ξK ∧
      φ.conductor = -1 ∧ NormalizedPsi T φ ∧
      (∀ x : T, φ.character x = (ψT).character ((eT:T)⁻¹*x)) ∧
      D.HasDifferent (2*b) ∧ IsMultiplicativeConductor D.E χ (2*b+1) ∧
      Matches T K φ (4*b) ξK π τ ∧ Nat.card (SelfTwist.X τ) = 9 ∧
      selfTwists T τ = AutomorphicSelfTwist.X T π ∧
      BoundaryTwistDigits.Realizes T b φ ϖ (selfTwists T τ) S₀ B₀ ∧
      (∀ g : T ≃ₐ[F] T, ∀ η ∈ selfTwists T τ, pull g η ∈ selfTwists T τ) ∧
      smooth F R ∧ Module.finrank ℂ R = 3 ∧ irreducibleOnWildInertia F R ∧
      irreducibleOnInertia F R ∧ LocalWeil.Irreducible F R ∧
      determinantCharacter R = ω ∧ Nonempty (restrict F T R ≅ τ) ∧ LocalWeil.swan F R = m := by
  obtain ⟨pi,hpi,_⟩ :=
    exists_uniformizer_and_algebra_adjoin_eq_top_of_residueDegree_eq_one T K hres
  obtain ⟨u,hu,hu₀,hε,φ,hφ,hφ₀,hsc⟩ := exists_normalized F T ht ψ hψ hψ₀
  obtain ⟨θ,I,κ,hC,hCM,hadB,hBM,hDep,_⟩ := A.boundary_norm_pullback T K ht hK he
    ψ hψ hp had ξ ha hc hdeg hres pi hpi N s hA (4*b) hb u hu hu₀ φ hφ hsc
  let B : CubicParameter T (4*b) := .mk K hdeg hres pi hpi (algebraMap T K (u:T) * βK)
    ((scaled_order T K βK u hu₀).trans (hb ▸ A.pullback_order T K he)) θ
  let π := rep I κ
  obtain ⟨D,χ,hgal,hD,hχ,_,hM,hn,hx,_,hdigits⟩ := cyclic_twists F T ht m hp N s hN hs b hb
    ϖ hϖ u hε e he₀ hlt φ hφ hφ₀ π B hadB ξK hBM hDep
  letI : Algebra.IsSeparable T D.E := hgal.1
  let τ := induced T D.E χ
  have hdet : determinantCharacter τ = (ω).comp (LocalWeil.inclusion F T) := by
    apply MonoidHom.ext
    intro g
    refine (hM.2.2.2.2.2.2.2.2.1 g).trans ?_
    change (ξK) (Units.map (algebraMap T K).toMonoidHom (recMap T g)) =
      ξ.character (A.scalarUnits (recMap F (LocalWeil.inclusion F T g)))
    rw [A.pullback_center T K ht hK ξ, recMap_inclusion]
  rw [hu] at hsc
  have hξ : ∀ (g : T ≃ₐ[F] T) (x y : B.Eˣ) (c : T),
      (x:B.E) = B.β + algebraMap T B.E c →
      (y:B.E) = B.β + algebraMap T B.E (g.symm c) → (ξK) y = (ξK) x := by
    intro g x y c hx' hy'
    change (x:K) = algebraMap T K (u:T) * βK + algebraMap T K c at hx'
    change (y:K) = algebraMap T K (u:T) * βK + algebraMap T K (g.symm c) at hy'
    rw [hu] at hx' hy'
    exact A.shifted_pullback T K ht hK ξ.character eT g x y c hx' hy'
  obtain ⟨hst,hinv⟩ := linear_invariance F T ht m hp N s hN hs b hb ϖ hϖ u φ hφ π B
    ξK hBM hDep ψ hsc hu hξ τ hM hn hx hdigits ω hdet
  obtain ⟨R,hR⟩ := tame_extension_swan F T (ringChar.eq (ResidueField F) 3) ht ψ hψ τ
    hM.2.1 hM.1 hM.2.2.2.1 hinv ω hdet m (hM.2.2.2.2.2.1.trans hb.symm)
  exact ⟨pi,hpi,θ,I,κ,φ,D,χ,hgal,R,hC,hCM,hφ,hφ₀,hsc,hD,hχ,hM,hn,hx,hdigits,hst,hR⟩

end GL3LLC.CubicParameter
