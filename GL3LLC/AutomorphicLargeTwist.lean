import GL3LLC.AutomorphicCubicFactors
import GL3LLC.BoundaryLinear

/-!
# Large twists of the adapted automorphic model

When twice the cubic Swan level is strictly smaller than three times
the twisting Swan level, the displacement by β/c is deep enough both
to kill the simple character and to linearize the determinant. The
remaining norm phase cancels the trace phase in the scalar formula.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits
open IwahoriDeterminantPhase Section17Supercuspidal CompactInducedLine

namespace AutomorphicCubic

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (hm : 0 < m) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V) (hind : IsInduced I χ ρ) (hρ : IsSupercuspidal ρ)
  (ν : LocalQuasiCharData F) (c : Fˣ) (hc : TwistCoefficient F ψ ν (c:F))
  (x : Eˣ) (hx : (x : E) = β + algebraMap F E (c:F))
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
  (hlt : 2*m < 3*(ν.conductor - 1))

local notation "ι" => algebraMap F E
local notation "e₃" => emb F E hdeg hres pi hpi
local notation "z₃" => Units.map (RingHom.toMonoidHom (algebraMap F E)) c

include hc hlt hβ in
theorem large_twist_depth :
    InIwahoriPower F (3*((ν.conductor-1 : ℕ):ℤ) - (m:ℤ)) (e₃ (β / ι (c:F))) := by
  have hram := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hdeg,hres,mul_one] at hram
  have hc' := (hc.1.resolve_left (fun h => by omega)).2
  have ho := CubicTwistResidue.scalar_order F E hram.symm _ (c:F) hc'
  rw [emb_mem_iff, div_mem_lattice_iff E _ _ _ _ ho, mem_lattice, hβ]
  exact WithTop.coe_le_coe.mpr (by dsimp only; omega)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E] [Module.Finite F E] in
include hx in
private theorem large_twist_displacement :
    ((x / z₃ : Eˣ) : E) - 1 = β / ι (c:F) := by
  have hn : ι (c:F) ≠ 0 := Units.ne_zero z₃
  rw [Units.val_div_eq_div_val,hx]
  change (_ + _) / ι (c:F) - 1 = _
  rw [add_div,div_self hn,add_sub_cancel_right]

include hm hβ htype hψ hc hx hchar hlt in
theorem large_character_value : ξ x = ξ z₃ := by
  have hd := large_twist_depth F E hdeg hres pi hpi ψ m β hβ ν c hc hlt
  have he : (embUnit F E hdeg hres pi hpi (x / z₃)).val - 1 = e₃ (β / ι (c:F)) := by
    rw [embUnit_val, ← large_twist_displacement F E β c x hx, map_sub, map_one]
  have hu : embUnit F E hdeg hres pi hpi (x / z₃) ∈ U F ((m/2+1 : ℕ):ℤ) (by omega) := by
    rw [mem_U,he]
    exact inIwahoriPower_antitone F (by omega) hd
  obtain ⟨_,hdeep⟩ := deep_character F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  obtain ⟨_,hfield⟩ := htype.1 (x / z₃)
  have hb : InIwahoriPower F (-(m:ℤ)) (e₃ β) := by
    rw [emb_mem_iff, mem_lattice, hβ]
    simp
  rw [← div_eq_one, ← map_div, ← hfield, hdeep _ hu, he]
  apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
  exact lattice_antitone F (by omega) (IwahoriTraceDual.trace_mem F
    (IwahoriTraceDual.mul_mem F hb hd))

include hdeg hres pi hpi hβ hc hx hlt in
theorem large_norm_value :
    ν.character (normUnits F E x / c^3) = ψ.character (Algebra.trace F E β) := by
  have hd := large_twist_depth F E hdeg hres pi hpi ψ m β hβ ν c hc hlt
  have ht : ((normUnits F E x / c^3 : Fˣ):F) = (1 + e₃ (β / ι (c:F))).det := by
    have he : 1 + e₃ (β / ι (c:F)) = e₃ ((x / z₃ : Eˣ):E) := by
      rw [← large_twist_displacement F E β c x hx, map_sub, map_one, add_sub_cancel]
    have hn : normUnits F E z₃ = c^3 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      change Algebra.norm F (ι (c:F)) = _
      rw [Algebra.norm_algebraMap, hdeg]
    rw [he, det_emb, ← hn, ← map_div]
    rfl
  have hn : ι (c:F) ≠ 0 := Units.ne_zero z₃
  rw [det_phase F ψ ν (c:F) hc (by omega) (by omega) (by omega) _ hd _ ht, trace_emb,
    ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_div_cancel₀ _ hn]

include hm hβ htype hψ hind hρ hc hchar hp hlt in
theorem large_twist_value (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (twist F ρ ν.character) ψ s =
      (ξ z₃ : ℂ)⁻¹ * LocalWeil.lineEpsilon F ν ψ Γ s ^ 3 := by
  have ho := shift_order F E hdeg hres m hp β hβ ψ ν (c:F) hc
  let y := Units.mk0 (β + ι (c:F)) ((ord_ne_top_iff E).mp (by rw [ho]; simp))
  obtain ⟨u,hu,he⟩ := scalar_value F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ
    ν (c:F) hc y rfl hchar hp (by omega)
  have hy := large_character_value F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype
    ν c hc y rfl hchar hlt
  have hn := large_norm_value F E hdeg hres pi hpi ψ m β hβ ν c hc y rfl hlt
  rw [he Γ s, Units.ext hu, hy, hn, mul_inv_cancel_right₀ (Units.ne_zero _)]

end AutomorphicCubic

namespace CubicParameter

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 F) V)
  (ξ : ContinuousQuasiChar A.E) (hmodel : A.Model ψ ρ ξ)

include hψ hchar hp hmodel in
theorem large_automorphic_at (ν : LocalQuasiCharData F) (hhi : 2*m < 3*(ν.conductor-1))
    (c : Fˣ) (hc : TwistCoefficient F ψ ν (c:F)) (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (twist F ρ ν.character) ψ s =
      (ξ (A.scalarUnits c) : ℂ)⁻¹ * LocalWeil.lineEpsilon F ν ψ Γ s ^ 3 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  obtain ⟨_,I,χ,htype,hind⟩ := hmodel
  have hρ := AutomorphicCubic.adapted_supercuspidal F A.E A.degree A.res A.pi A.uniformizer
    m hm hp ψ hψ hchar A.β A.order ξ I χ htype ρ hind
  exact AutomorphicCubic.large_twist_value F A.E A.degree A.res A.pi A.uniformizer
    ψ hψ m hm A.β A.order ξ I χ htype ρ hind hρ ν c hc hchar hp hhi Γ s

end CubicParameter
end GL3LLC
