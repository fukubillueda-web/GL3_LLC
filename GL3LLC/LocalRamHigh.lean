import GL3LLC.LocalRamTwist

/-!
# Even scalar twists

For 3d > m the middle subgroup already acts through the linear
character. The diagonal representatives turn the remaining sum into
the cube of the rank-one sum, also for dyadic residue fields.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam

open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open CubicInductionConstant EpsilonPower AutomorphicCubic CubicIwahoriBasis
open IwahoriUnits Section17IwahoriPowers GodementJacquet IwahoriTopology
open Section17Supercuspidal VectorInduction RankThree CubicStationaryArithmetic
open scoped Classical

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  {hdeg : Module.finrank F E = 3} {hres : residueDegree F E = 1}
  {pi : ringOfIntegers E} {hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)}
  {ψ : LocalAddCharData F} {m : ℕ} {β : E} {ξ : ContinuousQuasiChar E}
variable [Algebra.IsSeparable F E]
  (he : ramificationIndex F E = 3) (ht : ¬ residueCharacteristic F ∣ 3)
  (hψ : ψ.conductor = -1)
  (ν : LocalQuasiCharData F) (c : F) (hc : TwistCoefficient F ψ ν c)
  (x : Eˣ) (hx : (x:E) = β + algebraMap F E c)
  (hβ : ord E β = ((-(m:ℤ)):WithTop ℤ)) (hp : ¬ 3 ∣ m)
local notation "B₀" => emb F E hdeg hres pi hpi
local notation "j₀" => embUnit F E hdeg hres pi hpi
local notation "d₀" => ν.conductor - 1
local notation "q₀" => residueCard F
local notation "δ₀" => discriminantDet F E
variable (hlin : ∀ u ∈ unitFiltration E (m/2+1),
    ξ u = (traceAddCharData F E ψ).character (β * ((u:E)-1)))
local notation "ψ₁" => traceAddCharData F E ψ
local notation "χ₁" => (ξ * ν.character.compNorm : ContinuousQuasiChar E)
local notation "σ₀" => sign (residueCard F)
local notation "W₁" => LocalWeil.epsilon F
  (LocalWeil.induced F E (ξ * ν.character.compNorm)) ψ

namespace Model

variable (D : Model (F:=F) (E:=E) hdeg hres pi hpi ψ m β ξ)

include he ht hx in
/-- Cancellation of the type phase on the deep subgroup. -/
theorem deep_term (g : D.J) (hg : g.val ∈ U F ((m/2+1:ℕ):ℤ) (by omega)) :
    D.traceTerm (δ₀ * ν.character) (D.torus x * g) =
      D.traceTerm (δ₀ * ν.character) (D.torus x) *
        ((ν.character (Matrix.GeneralLinearGroup.det g.val) : ℂ)⁻¹ *
          (ψ.character (c * (g.val.val - 1).trace) : ℂ)) := by
  let z : ℂ := (ψ.character (B₀ β * (g.val.val-1)).trace : ℂ)
  have hz : z ≠ 0 := Units.ne_zero _
  have hrep : D.Λ g = z • (1 : Module.End ℂ D.V) := D.character g.val hg
  have hinv : D.Λ g⁻¹ = z⁻¹ • (1 : Module.End ℂ D.V) := by
    have hh : z • D.Λ g⁻¹ = (1 : Module.End ℂ D.V) := by
      rw [←one_mul (D.Λ g⁻¹),←smul_mul_assoc,←hrep,←map_mul D.Λ,mul_inv_cancel,map_one]
    rw [←hh,inv_smul_smul₀ hz]
  have hδ := LocalRam.determinant_unit F E hdeg he ht (Matrix.GeneralLinearGroup.det g.val)
    ((mem_unitGroup_iff_ord_eq_zero F _).mpr (ord_det_unit F _ _ _ hg))
  have htr : (j₀ x * g.val).val.trace = (j₀ x).val.trace +
      ((j₀ x).val * (g.val.val-1)).trace := by
    rw [mul_sub,mul_one,Matrix.trace_sub,add_sub_cancel,Units.val_mul]
  rw [traceTerm,traceTerm,Subgroup.coe_mul,torus_val,htr,
    trace_shift_mul F E hdeg hres pi hpi β c x hx,ContinuousAddChar.map_add_eq_mul,
    ContinuousAddChar.map_add_eq_mul,Units.val_mul,Units.val_mul,
    map_mul Matrix.GeneralLinearGroup.det,map_mul (δ₀ * ν.character),
    ContinuousQuasiChar.mul_apply _ _ (Matrix.GeneralLinearGroup.det g.val),hδ,one_mul,
    Units.val_mul,mul_inv_rev (D.torus x) g,map_mul D.Λ,hinv,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
  unfold z at *
  field_simp

variable (a : ℕ) (hd : ν.conductor-1 = 2*a) (hlt : m < 3*(ν.conductor-1))

include he ht hψ hc hx hβ hp hd hlt in
set_option maxHeartbeats 650000 in
theorem gj_high (u : Fˣ) (hu : (u:F) = c) (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    (D.auto.cls.twist (δ₀ * ν.character)).eps ψ s * term F ψ ν.character u 1 ^ 3 =
      term E (ψ₁) χ₁ x 1 * LocalWeil.lineEpsilon F ν ψ Γ s ^ 3 := by
  subst c
  letI := residueFieldFintype F
  have ha : 0 < a := by omega
  let ϖ := integralNorm F E pi
  have hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F) := by
    unfold ϖ
    rw [coe_integralNorm]
    exact CubicNormResidue.norm_uniformizer F E hres _ hpi
  let y := AutomorphicScalarSum.R F ϖ hϖ a ha
  have hy := AutomorphicScalarSum.R_mem F ϖ hϖ a ha
  have hle := U_antitone F (show 0 < ((m/2+1:ℕ):ℤ) by omega)
    (show 0 < 3*(a:ℤ) by omega) (by omega)
  let w : (Fin 3 → ResidueField F) → D.J := fun i => ⟨y i,D.deep (hle (hy i))⟩
  have hs' : S m (ν.conductor-1) = 3*(ν.conductor-1) := max_eq_right hlt.le
  have hord := order_shift (hdeg:=hdeg) (hres:=hres) ν (u:F) hc x hx hβ hp _ hs'
  have ho : unitOrder E x = -((3*(ν.conductor-1):ℕ):ℤ) := by
    apply WithTop.coe_injective
    rw [← ord_coe_eq_unitOrder,hord]
    simp
  have ht0 : D.traceTerm (δ₀ * ν.character) (D.torus x) =
      term E (ψ₁) χ₁ x 1 * (Module.finrank ℂ D.V:ℂ) := by
    have hv : (3:ℤ) ∣ unitOrder E x := by rw [ho];omega
    rw [D.traceTerm_scalar _ x (Or.inr hv),
      rectifier_term (hdeg:=hdeg) (hres:=hres) he ht _ ν.character x hord,hd,
      show 3 * (2*a) = 2*(3*a) by omega,pow_mul,sign_sq,one_pow,one_mul]
  have hsum (i) : D.traceTerm (δ₀ * ν.character) (D.torus x * w i) =
      (term E (ψ₁) χ₁ x 1 * (Module.finrank ℂ D.V : ℂ)) *
        ((ν.character (Matrix.GeneralLinearGroup.det (y i)) : ℂ)⁻¹ *
          (ψ.character ((u:F) * ((y i).val-1).trace) : ℂ)) := by
    rw [D.deep_term he ht ν (u:F) x hx _ (hle (hy i)),ht0]
  have hv := (hc.1.resolve_left (fun h => u.ne_zero h.2)).2
  have hcub := AutomorphicScalarSum.linear_cube F ϖ hϖ a ha ψ ν u hψ hd hv hc.2 Γ
  have hgj := D.gj he ht hψ ν (u:F) hc x hx hβ hp _ hs' (3*(a:ℤ)+1) (3*(a:ℤ))
    (by omega) (by omega) (by omega) (by omega) w hy
    (fun i j => (AutomorphicScalarSum.R_inv_mul_R_mem_iff F ϖ hϖ a ha i j).mp)
    (fun g hg => (AutomorphicScalarSum.exists_unique_R F ϖ hϖ a ha g hg).exists) s
  have hev : Even (3*(ν.conductor-1)) := ⟨3*a,by omega⟩
  rw [normalizer,if_pos hev] at hgj
  simp_rw [hsum] at hgj
  rw [←Finset.mul_sum] at hgj
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℂ) (M:=D.V)).ne' :
    (Module.finrank ℂ D.V:ℂ) ≠ 0)
  rw [mul_right_comm _ (term F ψ ν.character u 1 ^ 3),hgj,
    LocalWeil.lineEpsilon_cube F ψ hψ ν (by omega) Γ,←hcub,show term F ψ ν.character u 1 =
    (ν.character u:ℂ)⁻¹ * (ψ.character (u:F):ℂ) by simp [term]]
  unfold y
  ring

include he ht hψ hc hx hβ hp hd hlt hlin in
theorem compare_high (s : ℂ) :
    W₁ s = (D.auto.cls.twist (δ₀ * ν.character)).eps ψ s := by
  have hv := (hc.1.resolve_left (fun h => by omega)).2
  let u := Units.mk0 c ((ord_ne_top_iff F).mp (by rw [hv];simp))
  obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma F ν ψ) := AdmissibleGamma.exists_admissible
  apply mul_right_cancel₀ (pow_ne_zero 3 (term_ne F ψ ν.character u 1))
  exact (weil_high (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi)
    he ht hψ ν c hc x hx hβ hp hlin a hd hlt u rfl Γ s).trans
    (D.gj_high he ht hψ ν c hc x hx hβ hp a hd hlt u rfl Γ s).symm

end Model

end

end GL3LLC.LocalRam
