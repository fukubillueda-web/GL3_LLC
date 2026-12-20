import GL3LLC.LocalUnramTypes

/-!
# Local factors of unramified cubic types

Proposition prop:unramified-direct-epsilon, with the naïve compact
induction of the admissible pair. The proof uses only the local type,
the scalar-shell functional equation, and the finite rank-one formula.
There is no restriction on the residue characteristic.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram

open RankThree LocalWeil ArtinTraceCharacter EpsilonPower

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)

omit [IsGalois F L] in
include hdeg hres in
private theorem index_one : ramificationIndex F L = 1 := by
  rw [finrank_eq_ramificationIndex_mul_residueDegree, hres] at hdeg
  omega

set_option maxHeartbeats 1000000 in
/-- Minimal pair, additive character of conductor zero. The two Haar
normalizations are compared by the squared norm of the rank-one sum. -/
theorem minimal_zero (θ : Reg F L) (hθ : Minimal F L θ) (ν : ContinuousQuasiChar F)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)
    (Γ : AdmissibleGamma L (data F L (twisted F L θ ν)) (traceAddCharData F L ψ)) (s : ℂ) :
    ((compact F L hdeg hres θ).twist ν).standardEpsilon ψ s =
      lineEpsilon L (data F L (twisted F L θ ν)) (traceAddCharData F L ψ) Γ s := by
  have he := index_one F L hdeg hres
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let π := Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx]))
  have hπ : ord F (π:F) = 1 := by simpa [π] using hx
  let χ := data F L (twisted F L θ ν)
  let φ := traceAddCharData F L ψ
  let γ := denominator F L he π hπ χ ψ hψ
  let q := residueCard F
  let M := χ.conductor
  have hM : 0 < χ.conductor :=
    regular_conductor_pos F L hdeg χ (twisted F L θ ν).property
  have hq : 0 < q := by
    letI := residueFieldFintype F
    exact Fintype.card_pos (α := ResidueField F)
  obtain ⟨ω,hω,hrest⟩ := BH.naive_scalar (unramifiedPair F L hdeg hres θ)
  have hcentral := AutoClass.scalar_twist hω ν
  have hv : (ω * ν^3) π = χ.character (baseUnit F L π) :=
    scalar_twisted F L hdeg θ ω ν hrest π
  obtain ⟨hd,hc⟩ := ClassicalType.compact_trace F L hdeg hres θ hθ ν
  obtain ⟨H⟩ := ClassicalType.finite_type F L hdeg hres θ hθ ν he π hπ ψ hψ
  have hg := first_shell F _ _ hcentral π hπ ψ hψ hM _ hc hd
    (torusPhase L χ φ γ) (torusCharacter L χ) H s
  rw [torus_gauss, hv] at hg
  have hn := normalize_gauss q M hq s (finiteGaussSum χ φ γ)
    (finiteGaussSum_ne_zero χ φ γ) (norm_gauss F L hres χ φ γ hM)
  rw [lineEpsilon_independent L χ φ Γ γ, lineEpsilon, deltaFinite,
    power_residueDegree F L, hres]
  have hφ : φ.conductor = 0 := (trace_conductor F L he ψ).trans hψ
  conv =>
    rhs
    arg 2
    norm_num [hφ, power]
  have hcγ : (χ.character γ.val:ℂ) = (χ.character (baseUnit F L π):ℂ)^M := by
    change (χ.character ((baseUnit F L π)^M):ℂ) = _
    rw [map_pow, Units.val_pow_eq_pow_val]
  rw [hcγ, hg, mul_assoc ((χ.character (baseUnit F L π):ℂ)^M) (phase _), ← hn]
  ring

/-- Minimal pair for an arbitrary additive character. Scaling on both
sides is by the same scalar character and the same absolute-value power. -/
theorem minimal (θ : Reg F L) (hθ : Minimal F L θ) (ν : ContinuousQuasiChar F)
    (ψ : LocalAddCharData F)
    (Γ : AdmissibleGamma L (data F L (twisted F L θ ν)) (traceAddCharData F L ψ)) (s : ℂ) :
    ((compact F L hdeg hres θ).twist ν).standardEpsilon ψ s =
      lineEpsilon L (data F L (twisted F L θ ν)) (traceAddCharData F L ψ) Γ s := by
  obtain ⟨x,hx⟩ := exists_ord_eq F (-ψ.conductor)
  let u := Units.mk0 x ((ord_ne_top_iff F).mp (by rw [hx]; exact WithTop.coe_ne_top))
  have hu : unitOrder F u = -ψ.conductor := by
    apply WithTop.coe_injective (α := ℤ)
    rw [← ord_coe_eq_unitOrder]
    exact hx
  have hφ : (scaleAddCharData F ψ u).conductor = 0 := by
    rw [scaleAddCharData_conductor, hu, add_neg_cancel]
  let χ := data F L (twisted F L θ ν)
  obtain ⟨γ⟩ := AdmissibleGamma.exists_admissible (F := L) (χ := χ)
    (ψ := traceAddCharData F L (scaleAddCharData F ψ u))
  have h := minimal_zero F L hdeg hres θ hθ ν _ hφ γ s
  obtain ⟨ω,hω,hrest⟩ := BH.naive_scalar (unramifiedPair F L hdeg hres θ)
  have hcentral : ((compact F L hdeg hres θ).twist ν).Scalar (ω * ν^3) :=
    AutoClass.scalar_twist hω ν
  have hv : (ω * ν^3) u = χ.character (baseUnit F L u) :=
    scalar_twisted F L hdeg θ ω ν hrest u
  rw [AutoClass.epsilon_scale _ _ hcentral, hv,
    line_scale F L (index_one F L hdeg hres) hres χ ψ u Γ γ s] at h
  exact mul_left_cancel₀ (χ.character (baseUnit F L u)).ne_zero
    (mul_right_cancel₀ (power_ne_zero F _ _) h)

/-- Every regular pair, all determinant twists, and every nontrivial
additive character. The least-conductor reduction uses only compatibility
of local compact induction with determinant twists. -/
theorem direct_standard (ξ : Reg F L) (ν : ContinuousQuasiChar F)
    (ψ : LocalAddCharData F)
    (Γ : AdmissibleGamma L (data F L (twisted F L ξ ν)) (traceAddCharData F L ψ)) (s : ℂ) :
    ((compact F L hdeg hres ξ).twist ν).standardEpsilon ψ s =
      lineEpsilon L (data F L (twisted F L ξ ν)) (traceAddCharData F L ψ) Γ s := by
  obtain ⟨θ,hθ,μ,rfl⟩ := exists_minimal F L ξ
  revert Γ
  rw [compact_twist, AutoClass.twist_twist, twisted_mul]
  exact fun γ => minimal F L hdeg hres θ hθ (μ*ν) ψ γ s

/-- The normalization of the main matching predicate. -/
theorem direct_epsilon (ξ : Reg F L) (ν : ContinuousQuasiChar F)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (Γ : AdmissibleGamma L (canonicalLocalQuasiCharData L (ξ.val * ν.compNorm))
      (traceAddCharData F L ψ)) (s : ℂ) :
    ((BH.naive F (unramifiedPair F L hdeg hres ξ).parameter).val.twist ν).eps ψ s =
      lineEpsilon L (canonicalLocalQuasiCharData L (ξ.val * ν.compNorm))
        (traceAddCharData F L ψ) Γ s := by
  rw [← AutoClass.epsilon_normalized _ ψ hψ]
  exact direct_standard F L hdeg hres ξ ν ψ Γ s

end GL3LLC.LocalUnram

#print axioms GL3LLC.LocalUnram.Top.matrixLayer
#print axioms GL3LLC.LocalUnram.Top.torusLayer
#print axioms GL3LLC.LocalUnram.Top.label
#print axioms GL3LLC.LocalUnram.Top.unitLift_value
#print axioms GL3LLC.LocalUnram.Jet.transverse_sum
#print axioms GL3LLC.LocalUnram.DVR.transverse_sum
#print axioms GL3LLC.LocalUnram.FiniteType.matrix_gauss
#print axioms GL3LLC.LocalUnram.ClassicalType.matrix_gauss
#print axioms GL3LLC.LocalUnram.direct_epsilon

