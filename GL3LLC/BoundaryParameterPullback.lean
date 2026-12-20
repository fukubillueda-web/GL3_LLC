import GL3LLC.BoundaryModelScale
import GL3LLC.BoundaryOcticSplitting
import GL3LLC.MixedReduction

/-!
# Transport of an adapted cubic parameter to the compositum

The inducing character is the actual pullback by the relative norm.
Trace transitivity transports its restriction to the half-depth layer.
The determinant character on the base is transported by the norm of
the tame extension, and the value on the rescaled cubic generator is
an explicit power of the value in the original cubic field.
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

omit [CharZero F] [CharP (ResidueField F) 3] [Algebra F K] [Algebra T K]
  [ValuativeExtension F K] [ValuativeExtension T K] [IsScalarTower F A.E K]
  [IsScalarTower F T K] [Module.Finite F T] [Module.Finite F K] [Module.Finite A.E K]
  [Module.Finite T K] in
include he in
theorem pullback_order :
    ord K βK = ((-((eT*m:ℕ):ℤ):ℤ):WithTop ℤ) := by
  rw [ord_algebraMap, he, A.beta_order, ← WithTop.coe_nsmul, nsmul_eq_mul,
    Nat.cast_mul, mul_neg]

omit [CharZero F] [CharP (ResidueField F) 3] in
include ht hp in
theorem pullback_prime : ¬ 3 ∣ eT * m := by
  refine fun h => ht ?_
  rw [finrank_eq_ramificationIndex_mul_residueDegree F T]
  exact dvd_mul_of_dvd_left ((Nat.prime_three.dvd_mul.mp h).resolve_right hp) _

omit [CharP (ResidueField F) 3] [ValuativeExtension F K] [ValuativeExtension T K]
  [Module.Finite F K] in
include hp had ha hc he in
theorem pullback_phase (v : Kˣ) (hv : v ∈ unitFiltration K ((eT*m+1)/2)) :
    (ξK) v = (ψT).character (Algebra.trace T K (βK * ((v:K)-1))) := by
  letI := A.char_zero
  have hm : 0 < m := by omega
  have h := BoundaryFieldPullback.linearization A.E K eT he m hm ξ.character
    (traceAddCharData F A.E ψ) A.β (A.adapted_linear ψ hm had _ ha)
    (fun y hy => ξ.isConductor.trivial y (unitFiltration_antitone A.E (by omega) hy)) v hv
  rw [traceAddCharData_apply, ← trace_commute F A.E T K,
    ← Algebra.smul_def, map_smul, smul_eq_mul]
  exact h

omit [Algebra F K] [Algebra T K] [ValuativeExtension F K] [ValuativeExtension T K]
  [IsScalarTower F A.E K] [IsScalarTower F T K] [Module.Finite F T] [Module.Finite F K]
  [Module.Finite T K] in
include he ht hK in
theorem pullback_swan :
    (canonicalLocalQuasiCharData K ξK).conductor - 1 = eT * (ξ.conductor - 1) := by
  letI := A.char_zero
  letI := BoundaryOctic.residue_three F A.E
  exact BoundaryFieldPullback.swan A.E K eT he (ringChar.eq (ResidueField A.E) 3)
    (by rwa [hK]) ξ _ rfl

omit [CharZero F] [CharP (ResidueField F) 3] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [ValuativeExtension F T] [ValuativeExtension F K]
  [ValuativeExtension T K] [Module.Finite F K] [Module.Finite T K] in
include ht hK in
theorem pullback_center (x : Tˣ) :
    (ξK) (Units.map (algebraMap T K).toMonoidHom x) =
      ξ.character (A.scalarUnits (normUnits F T x)) := by
  rw [ContinuousQuasiChar.compNorm_apply]
  apply congrArg ξ.character
  exact Units.ext (norm_from_T F A.E T K A.degree ht hK (x:T))

omit [CharZero F] [CharP (ResidueField F) 3] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra T K] [ValuativeExtension F T]
  [ValuativeExtension F K] [ValuativeExtension T K] [IsScalarTower F T K] [Module.Finite F T]
  [Module.Finite F K] [Module.Finite T K] in
include hK in
theorem pullback_generator (u : Fˣ) :
    (ξK) (Units.map (algebraMap F K).toMonoidHom u *
      Units.map (algebraMap A.E K).toMonoidHom A.paramUnit) =
      ξ.character (A.scalarUnits u) ^ Module.finrank F T *
        ξ.character A.paramUnit ^ Module.finrank F T := by
  rw [ContinuousQuasiChar.compNorm_apply, ← mul_pow, ← map_mul, ← map_pow]
  apply congrArg ξ.character
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact norm_scalar_mul F A.E T K hK (u:F) A.β

omit [CharZero F] [CharP (ResidueField F) 3] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [ValuativeExtension F T] [ValuativeExtension F K]
  [ValuativeExtension A.E K] [ValuativeExtension T K] [Module.Finite F T] [Module.Finite F K]
  [Module.Finite A.E K] [Module.Finite T K] in
theorem pullback_depressed (N s : F) (hA : A.Depressed N s) (u : T) :
    (algebraMap T K u * βK)^3 + algebraMap T K (u^2 * algebraMap F T s) *
        (algebraMap T K u * βK) = algebraMap T K (u^3 * algebraMap F T N) := by
  have hs (x : F) : algebraMap T K (algebraMap F T x) = algebraMap A.E K (algebraMap F A.E x) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [map_mul, map_mul (algebraMap T K) _ (algebraMap F T N), hs, hs, map_pow, map_pow,
    ← show A.β^3 + algebraMap F A.E s*A.β = algebraMap F A.E N from hA,
    map_add, map_mul, map_pow]
  ring

end GL3LLC.CubicParameter
