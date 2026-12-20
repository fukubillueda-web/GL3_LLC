import GL3LLC.ClassicalIntertwining
import GL3LLC.AdaptedCompact
import GL3LLC.AdaptedOpen

/-!
# Intertwining and supercuspidality of the adapted compact induction

The classical simple-character bound first puts an intertwiner in the
extended group. The even plane calculation then excludes every other
coset of the inducing group. This proves the hypotheses of the compact
induction criterion for the actual line.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits IwahoriPlane
open IwahoriDeterminantPhase CubicStationaryArithmetic Section17Supercuspidal
open Section17ClassicalDepth CompactInducedLine

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

open ClassicalIntertwining CubicMinimalGenerator

variable (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3)
  (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)

include hm hp hψ hβ in
theorem simple_intertwining
    (θ : simpleGroup F E hdeg hres pi hpi m →* ℂˣ)
    (hθ : Simple F E hdeg hres pi hpi m ψ β θ) (g : Group3 F) (hg : Intertwines _ θ g) :
    g ∈ extendedGroup F E hdeg hres pi hpi m hm := by
  let ϖ : F := integralNorm F E pi
  have hϖ : (ValuativeRel.valuation F).IsUniformizer ϖ := by
    unfold ϖ
    rw [coe_integralNorm]
    exact CubicNormResidue.norm_uniformizer F E hres _ hpi
  exact minimal_intertwining F E hdeg hres pi hpi m hm ψ hψ β hβ
    (adjoin_eq_top F E hdeg hres m hp β hβ)
    (coprime_ramificationIndex F E hdeg hres m hp) ϖ hϖ
    (residue_ne_zero F E hdeg hres m β hβ ϖ hϖ)
    (residue_adjoin_eq_top F E hdeg hres m β hβ ϖ hϖ)
    (embUnit_conj_layer F E hdeg hres pi hpi) θ hθ g hg

private theorem layer_eq (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (he : j = k) :
    fieldLayer F E hdeg hres pi hpi j hj = fieldLayer F E hdeg hres pi hpi k hk := by
  subst k
  rfl

include hm hp hψ hchar hβ htype

set_option maxHeartbeats 900000 in
theorem inducing_intertwining (g : Group3 F) : Intertwines I χ g ↔ g ∈ I := by
  refine ⟨fun hg => ?_, ClassicalIntertwining.self I χ g⟩
  obtain ⟨hle, hs, _⟩ := simple_restriction F E hdeg hres pi hpi m hm ψ hψ hchar β hβ ξ I χ htype
  have hJ := simple_intertwining F E hdeg hres pi hpi m hm hp ψ hψ β hβ _ hs g
    (ClassicalIntertwining.restrict I _ hle χ g hg)
  unfold extendedGroup at hJ
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨h, he⟩ := he
    have he' : m = 2*h := by omega
    have hh : 0 < h := by omega
    have hnd : ¬ 3 ∣ h := by omega
    have hβ' : ord E β = ((-((2*h : ℕ) : ℤ)) : WithTop ℤ) := he' ▸ hβ
    rw [layer_eq F E hdeg hres pi hpi _ h _ hh (by omega)] at hJ
    rw [even_group F E hdeg hres pi hpi m ψ β ξ I χ htype h hh he']
    by_contra hn
    obtain ⟨k, hk⟩ := phase_moves F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ' g hJ hn
    obtain ⟨hK, hphase⟩ := (htype.2.2 h hh he').2
    have hc := plane_normal F E hdeg hres pi hpi h hh g hJ k.val k.property
    have hv := hg k.val (hK k.property) (hK hc)
    rw [hphase _ hc, hphase _ k.property] at hv
    exact hk hv
  · rw [odd_group F E hdeg hres pi hpi m hm ψ β ξ I χ htype ho]
    obtain ⟨r, hr⟩ := ho
    rw [layer_eq F E hdeg hres pi hpi _ (m/2+1) _ (by omega) (by omega)] at hJ
    exact hJ

/-- Every realization of the adapted compact induction is supercuspidal. -/
theorem adapted_supercuspidal {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Group3 F) V) (hind : IsInduced I χ ρ) : IsSupercuspidal ρ :=
  compact_induction F I χ
    (adapted_isOpen F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar)
    (adapted_ker_isOpen F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar)
    (AdaptedCompact.compact_mod_center F E hdeg hres pi hpi ψ m hm β ξ I χ htype)
    (inducing_intertwining F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ ξ I χ htype)
    ρ hind

end
end GL3LLC.AutomorphicCubic
