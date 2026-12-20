import GL3LLC.BoundaryParameterPullback
import GL3LLC.BoundaryTraceNormalization
import GL3LLC.BoundaryPrimedQuartic

/-!
# Norm pullback of the adapted boundary data

The original and rescaled parameters are specified over the same
field and their inductions use the same line and underlying space.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic GodementJacquet CompactInducedLine Section17ClassicalDepth
open Section17Supercuspidal ArtinTraceCharacter BoundaryCompositum

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A : CubicParameter F m)
  (T K : Type) [Field T] [Field K]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra F T] [Algebra F K] [Algebra A.E K] [Algebra T K]
  [ValuativeExtension F T] [ValuativeExtension F K]
  [ValuativeExtension A.E K] [ValuativeExtension T K]
  [IsScalarTower F A.E K] [IsScalarTower F T K]
  [Module.Finite F T] [Module.Finite F K] [Module.Finite A.E K] [Module.Finite T K]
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

open BoundaryTraceNormalization CubicResidueData

variable [IsGalois F T] (hdeg : Module.finrank T K = 3) (hres : residueDegree T K = 1)
  (pi : ringOfIntegers K) (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
  (N s : F) (hA : A.Depressed N s)

variable (l : ℕ) (hl : ramificationIndex F T * m = l)
  (u : ringOfIntegers T) (hu : (u:T) = (ramificationIndex F T:T)) (hu₀ : ord T (u:T) = 0)
  (φ : LocalAddCharData T) (hφ : φ.conductor = -1)
  (hsc : ∀ x : T, φ.character x =
    (traceAddCharData F T ψ).character ((u:T)⁻¹*x))

omit [CharZero F] [IsGalois F T] in
noncomputable def indexUnit (ht : ¬ 3 ∣ Module.finrank F T) : Fˣ :=
  Units.mk0 (eT : F) ((ord_ne_top_iff F).mp (by rw [ord_index F T ht]; simp))

omit [ValuativeExtension F K] [Module.Finite F K] in
include he ht hK hp hψ had ha hc hl hu hu₀ hφ hsc hA in
set_option maxHeartbeats 1400000 in
/-- Both character models, the Swan conductors, central action, and
the exact value of the norm pullback at the primed generator. -/
theorem boundary_norm_pullback :
    ∃ (θ : simpleGroup T K hdeg hres pi hpi l →* ℂˣ)
      (I : Subgroup (Group3 T)) (χ : I →* ℂˣ),
      let ho : ord K βK = ((-(l:ℤ):ℤ):WithTop ℤ) := hl ▸ A.pullback_order T K he
      let C : CubicParameter T l := .mk K hdeg hres pi hpi βK ho θ
      let B : CubicParameter T l := .mk K hdeg hres pi hpi (algebraMap T K (u:T) * βK)
        ((scaled_order T K βK u hu₀).trans ho) θ
      let π := rep I χ
      C.IsAdapted ψT ∧ C.Model ψT π ξK ∧
      B.IsAdapted φ ∧ B.Model φ π ξK ∧
      B.Depressed ((u:T)^3 * algebraMap F T N) ((u:T)^2 * algebraMap F T s) ∧
      IsSupercuspidal π ∧ swanConductor T π = l ∧
      (canonicalLocalQuasiCharData K ξK).conductor - 1 = eT * (ξ.conductor - 1) ∧
      (∀ (t : Tˣ) (v : space I χ),
        π (Units.map (algebraMap T (Mat T)).toMonoidHom t) v =
          (ξ.character (A.scalarUnits (normUnits F T t)) : ℂ) • v) ∧
      (ξK) B.paramUnit =
        ξ.character (A.scalarUnits (indexUnit (F := F) T ht)) ^ Module.finrank F T *
          ξ.character A.paramUnit ^ Module.finrank F T := by
  subst l
  have hψT := TameHighCoefficient.trace_conductor F T (ringChar.eq (ResidueField F) 3) ht ψ hψ
  letI := BoundaryOctic.residue_three F T
  have hp' := pullback_prime T ht hp
  have hm' : 0 < eT*m := Nat.pos_of_ne_zero fun hz => hp' (by simp [hz])
  obtain ⟨θ,I,χ,hadC,hC,hadB,hB,hπ,hs,hcent⟩ := scaled_models T K hdeg hres pi hpi
    (eT*m) hm' hp' ψT hψT (ringChar.eq (ResidueField T) 3) βK (A.pullback_order T K he)
    ξK (A.pullback_phase T K he ψ hp had ξ ha hc) u hu₀ φ hsc hφ
  refine ⟨θ,I,χ,hadC,hC,hadB,hB,A.pullback_depressed T K N s hA (u:T),hπ,hs,
    A.pullback_swan T K ht hK he ξ,?_,?_⟩
  · intro t v
    rw [hcent, A.pullback_center T K ht hK ξ t]
  · refine Eq.trans (congrArg (ξK) ?_) (A.pullback_generator T K hK ξ (indexUnit (F := F) T ht))
    apply Units.ext
    change algebraMap T K (u:T) * βK = algebraMap F K (eT:F) * βK
    rw [hu, map_natCast, map_natCast]

end GL3LLC.CubicParameter
