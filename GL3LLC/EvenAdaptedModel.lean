import GL3LLC.TorusCommutator
import GL3LLC.AmbientType
import GL3LLC.AdaptedSubgroups
import GL3LLC.IwahoriPlaneDiagonal
import GL3LLC.AdaptedFieldRestriction

/-!
# The character in the even extended type

At level 2h we use the dimension of the Heisenberg type and the two
scalar actions prescribed by the adapted simple character. The existence
and uniqueness of the plane extension, and both inductions, are deductions.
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

variable (h : ℕ) (hh : 0 < h)

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "P₃" => planeGroup F E hdeg hres pi hpi h hh
local notation "U₃" => U F (h : ℤ) (Int.natCast_pos.mpr hh)

local notation "J₃" => fieldLayer F E hdeg hres pi hpi h hh
local notation "I₃" => evenI F E hdeg hres pi hpi h hh


open AmbientType CompactLineCriterion IwahoriPlaneField

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (hnd : ¬ 3 ∣ h) (β : E) (hβ : ord E β = ((-((2*h : ℕ) : ℤ)) : WithTop ℤ))
  {W : Type} [AddCommGroup W] [Module ℂ W] (Λ : Representation ℂ (fieldLayer F E hdeg hres pi hpi h hh) W)

local notation "φ₃" => IwahoriQuadraticCharacter.character F E hdeg hres pi hpi ψ hψ hchar h hh hnd β hβ
local notation "B₃" => emb F E hdeg hres pi hpi β
local notation "i₃" => evenI_le_layer F E hdeg hres pi hpi h hh
local notation "l₃" => plane_le_evenI F E hdeg hres pi hpi h hh
local notation "D₃" => U F ((h : ℤ) + 1) (add_pos (Int.natCast_pos.mpr hh) zero_lt_one)


theorem deep_le_plane : D₃ ≤ P₃ := U_le_K F _ _ _ _

local notation "d₃" => deep_le_plane F E hdeg hres pi hpi h hh
local notation "f₃" => field_mem_layer F E hdeg hres pi hpi h hh

variable (hdim : Module.finrank ℂ W = residueCard F)
  (hdeep : ∀ (g : Group3 F) (hg : g ∈ U F ((h : ℤ) + 1) (by omega)) (v : W),
    Λ ⟨g, evenI_le_layer F E hdeg hres pi hpi h hh
      (plane_le_evenI F E hdeg hres pi hpi h hh (deep_le_plane F E hdeg hres pi hpi h hh hg))⟩ v =
      (ψ.character (emb F E hdeg hres pi hpi β * (g.val - 1)).trace : ℂ) • v)
  (hadapt : ∀ t ∈ unitFiltration E h, ∀ v : W,
    Λ ⟨embUnit F E hdeg hres pi hpi t, field_mem_layer F E hdeg hres pi hpi h hh t⟩ v =
      (ψ.character (emb F E hdeg hres pi hpi β * ((embUnit F E hdeg hres pi hpi t).val - 1)).trace : ℂ) • v)

include hdeep in
private theorem deep_acts (g : Group3 F) (hg : g ∈ D₃) : ActsBy P₃ J₃ φ₃ Λ g := by
  intro hk _ v
  rw [hdeep g hg, IwahoriQuadraticCharacter.character_apply]
  exact congrArg (fun z : ℂˣ => (z : ℂ) • v)
    (phase_deep F E hdeg hres pi hpi ψ hψ hchar h hh β hβ g hg).symm

include hadapt in
private theorem field_acts (t : Eˣ) (ht : t ∈ unitFiltration E h) :
    ActsBy P₃ J₃ φ₃ Λ (e₃ t) := by
  intro hk _ v
  rw [hadapt t ht, IwahoriQuadraticCharacter.character_apply]
  exact congrArg (fun z : ℂˣ => (z : ℂ) • v)
    (phase_field F E hdeg hres pi hpi ψ hψ hchar h hh β hβ t ht).symm

include hdeep hadapt

set_option maxHeartbeats 1200000 in
private theorem size_and_line
    (hd : Module.finrank ℂ W = residueCard F ∨ (FiniteDimensional ℂ W ∧ Λ.IsIrreducible)) :
    Module.finrank ℂ W = residueCard F ∧
    ∃ χ : I₃ →* ℂˣ, Extends P₃ I₃ l₃ φ₃ χ ∧ AmbientType.Contains I₃ J₃ i₃ Λ χ ∧
      IsInduced ((I₃).subgroupOf J₃) (AmbientType.restrict I₃ J₃ i₃ χ) Λ ∧
      ∀ χ', Extends P₃ I₃ l₃ φ₃ χ' → AmbientType.Contains I₃ J₃ i₃ Λ χ' → χ' = χ := by
  letI := residueFieldFintype F
  have ht := planeTransversal_mem F E hdeg hres pi hpi h hh
  refine AmbientType.model P₃ I₃ J₃ l₃ i₃ φ₃ Λ
    (planeTransversal F E hdeg hres pi hpi h hh) (krep F E hdeg hres pi hpi h hh)
    (fun z => U_le_layer F E hdeg hres pi hpi h hh (ht z))
    (krep_mem F E hdeg hres pi hpi h hh) hd
    (TorusProduct.commutator e₃ P₃ (embUnit_conj_planeGroup F E hdeg hres pi hpi h hh)
      φ₃ (fun t k => phase_conj_field F E hdeg hres pi hpi ψ β t k.val))
    (layer_cover F E hdeg hres pi hpi h hh) (layer_sep F E hdeg hres pi hpi h hh hchar)
    (plane_normal F E hdeg hres pi hpi h hh)
    (phase_inv_I F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ)
    (phase_moves F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ) ?_ ?_
  · intro i k hk
    exact deep_acts F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ Λ hdeep _
      (U_plane_commutator F E hdeg hres pi hpi h hh _ (ht i) k hk)
  · intro k hk
    obtain ⟨z, t, u, ht', hu, rfl⟩ := krep_cover F E hdeg hres pi hpi h hh hchar k hk
    refine ⟨z, ?_⟩
    rw [mul_inv_cancel_right]
    have hs := (embUnit_mem_planeGroup_iff F E hdeg hres pi hpi hchar h hh t).mpr ht'
    exact actsBy_mul P₃ J₃ φ₃ Λ hs (d₃ hu) ((l₃).trans i₃)
      (field_acts F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ Λ hadapt t ht')
      (deep_acts F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ Λ hdeep u hu)


include hψ hchar hnd hβ in
/-- The dimension follows from the scalar actions and irreducibility,
without assuming the Heisenberg dimension formula. -/
theorem even_type_dimension [FiniteDimensional ℂ W] (hirr : Λ.IsIrreducible) :
    Module.finrank ℂ W = residueCard F :=
  (size_and_line F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ Λ hdeep hadapt
    (.inr ⟨inferInstance, hirr⟩)).1

include hdim

set_option maxHeartbeats 1200000 in
/-- The character is unique among the characters in the restriction
with the prescribed quadratic action on the plane. -/
theorem even_type_line :
    ∃ χ : I₃ →* ℂˣ, Extends P₃ I₃ l₃ φ₃ χ ∧ AmbientType.Contains I₃ J₃ i₃ Λ χ ∧
      IsInduced ((I₃).subgroupOf J₃) (AmbientType.restrict I₃ J₃ i₃ χ) Λ ∧
      ∀ χ', Extends P₃ I₃ l₃ φ₃ χ' → AmbientType.Contains I₃ J₃ i₃ Λ χ' → χ' = χ :=
  (size_and_line F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ Λ hdeep hadapt
    (.inl hdim)).2

include hψ hchar hnd hβ in
set_option maxHeartbeats 1200000 in
/-- The parametrization for even depth. The restriction to the field
is continuous. On any field unit acting by a scalar on Λ this is
precisely that scalar, in particular on the simple-character subgroup. -/
theorem even_adapted_model (V : Type) [AddCommGroup V] [Module ℂ V] :
    ∃ ξ : ContinuousQuasiChar E, ∃ χ : I₃ →* ℂˣ,
      Adapted F E hdeg hres pi hpi ψ (2*h) β ξ I₃ χ ∧
      AmbientType.Contains I₃ J₃ i₃ Λ χ ∧
      (∀ (t : Eˣ) (z : ℂˣ), (∀ v : W, Λ ⟨e₃ t, f₃ t⟩ v = (z : ℂ) • v) → ξ t = z) ∧
      ∀ ρ : Representation ℂ (Group3 F) V,
        VectorInduction.IsInduced J₃ Λ ρ → IsInduced I₃ χ ρ := by
  obtain ⟨χ, he, hocc, hind, _⟩ :=
    even_type_line F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ Λ hdim hdeep hadapt
  have ht := field_mem_evenI F E hdeg hres pi hpi h hh
  have hlin (t : Eˣ) (hu : t ∈ unitFiltration E (2*h/2+1)) :
      χ ⟨e₃ t, ht t⟩ = ψ.character (B₃ * ((e₃ t).val-1)).trace := by
    have ht' := unitFiltration_antitone E (show h ≤ 2*h/2+1 by omega) hu
    have hk := (embUnit_mem_planeGroup_iff F E hdeg hres pi hpi hchar h hh t).mpr ht'
    exact (he ⟨e₃ t, hk⟩).trans
      (phase_field F E hdeg hres pi hpi ψ hψ hchar h hh β hβ t ht')
  obtain ⟨ξ, hξ⟩ := exists_field_restriction F E hdeg hres pi hpi ψ hψ (2*h) β hβ I₃ χ ht hlin
  refine ⟨ξ, χ, ?_, hocc, ?_, ?_⟩
  · refine ⟨fun t => ⟨ht t, hξ t⟩, ?_, ?_⟩
    · rintro ⟨a, ha⟩
      omega
    · intro j hj heq
      have : j = h := by omega
      subst j
      exact ⟨evenI_decomp F E hdeg hres pi hpi h hh, l₃, fun k hk => he ⟨k,hk⟩⟩
  · intro t z hz
    obtain ⟨v, hv, hvχ⟩ := hocc
    have ha : Λ ⟨e₃ t, f₃ t⟩ v = (χ ⟨e₃ t, ht t⟩ : ℂ) • v :=
      hvχ ⟨⟨e₃ t, f₃ t⟩, ht t⟩
    rw [hz, hξ] at ha
    exact Units.ext (smul_left_injective ℂ hv ha.symm)
  · intro ρ hρ
    exact VectorInduction.transitivity I₃ J₃ i₃ χ Λ ρ hind hρ

end
end GL3LLC.AutomorphicCubic
