import GL3LLC.AdaptedUniqueness
import GL3LLC.OddTypeDimension
import GL3LLC.EvenAdaptedModel
import GL3LLC.ClassicalTypeSpace
import GL3LLC.SimpleAdaptedRestriction

/-!
# Exhaustion for a fixed adapted simple character

Start with the occurrence of θ in an actual supercuspidal representation.
Its natural type on the θ-space has dimension one or q by the plane
argument. The resulting inducing line has the prescribed restriction
on all principal field units.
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
  {V : Type} [AddCommGroup V] [Module ℂ V]

open CompactLineCriterion IwahoriPlaneField

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "B₃" => emb F E hdeg hres pi hpi β
local notation "H₃" => simpleGroup F E hdeg hres pi hpi m

private theorem type_action {G : Type} [Group G] (H J : Subgroup G)
    (θ : H →* ℂˣ) (ρ : Representation ℂ G V)
    (Λ : Representation ℂ J (weightSpace ρ H θ))
    (hΛ : ∀ g v, (Λ g v).val = ρ g.val v.val)
    (g : G) (hg : g ∈ H) (hj : g ∈ J) (v : weightSpace ρ H θ) :
    Λ ⟨g,hj⟩ v = (θ ⟨g,hg⟩ : ℂ) • v := by
  apply Subtype.ext
  rw [hΛ]
  exact v.property ⟨g,hg⟩

variable (θ : simpleGroup F E hdeg hres pi hpi m →* ℂˣ)
  (hs : SimpleAdapted F E hdeg hres pi hpi m ψ β θ)
  (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
  (hocc : Occurs ρ _ θ)

include hm hp hψ hβ hs hρ hocc

set_option maxHeartbeats 1000000 in
private theorem extract_odd (h : ℕ) (he : m = 2*h+1) :
    ∃ ξ : ContinuousQuasiChar E,
      (∀ t (ht : t ∈ unitFiltration E 1),
        ξ t = θ ⟨e₃ t, principal_mem_simple F E hdeg hres pi hpi m t ht⟩) ∧
      ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
        Adapted F E hdeg hres pi hpi ψ m β ξ I χ ∧ IsInduced I χ ρ := by
  let W := weightSpace ρ H₃ θ
  let J := fieldLayer F E hdeg hres pi hpi (h+1) (Nat.succ_pos h)
  letI : FiniteDimensional ℂ W :=
    finite_simple_space F E hdeg hres pi hpi m ψ hψ β hβ θ hs.1 ρ hρ
  obtain ⟨Λ, hΛ, hi, hind⟩ := simple_type_space F E hdeg hres pi hpi m hm hp ψ hψ β hβ θ hs.1
    (h+1) (by omega) (by omega) ρ hρ hocc
  have ha (g : Group3 F) (hg : g ∈ U F ((h+1 : ℕ) : ℤ) (by omega)) (v : W) :
      Λ ⟨g, U_le_layer F E hdeg hres pi hpi (h+1) (by omega) hg⟩ v =
        (ψ.character (B₃ * (g.val - 1)).trace : ℂ) • v := by
    have hU : g ∈ U F ((m/2+1 : ℕ) : ℤ) (by omega) := U_antitone F _ _ (by omega) hg
    have hg' := deep_le_simple F E hdeg hres pi hpi m hU
    rw [type_action H₃ J θ ρ Λ hΛ g hg', hs.1 g hU]
  have hd := odd_type_dimension F E hdeg hres pi hpi ψ h β Λ hi ha
  have hβ' : ord E β = ((-((2*h+1 : ℕ) : ℤ)) : WithTop ℤ) := he ▸ hβ
  obtain ⟨ξ, χ, had, hscalar, hrep⟩ :=
    odd_adapted_model F E hdeg hres pi hpi ψ hψ h β hβ' V Λ hd ha
  refine ⟨ξ, ?_, J, χ, he.symm ▸ had, hrep ρ hind⟩
  intro t ht
  letI : Nontrivial W := PlaneEigenvector.nontrivial_of_irreducible Λ hi
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  have h1 := odd_field_action F E hdeg hres pi hpi ψ h β ξ χ had Λ hscalar t v
  have h2 := type_action H₃ J θ ρ Λ hΛ (e₃ t)
    (principal_mem_simple F E hdeg hres pi hpi m t ht)
    (field_mem_layer F E hdeg hres pi hpi (h+1) (by omega) t) v
  exact Units.ext (smul_left_injective ℂ hv (h1.symm.trans h2))

include hchar

set_option maxHeartbeats 1300000 in
private theorem extract_even (h : ℕ) (hh : 0 < h) (he : m = 2*h) :
    ∃ ξ : ContinuousQuasiChar E,
      (∀ t (ht : t ∈ unitFiltration E 1),
        ξ t = θ ⟨e₃ t, principal_mem_simple F E hdeg hres pi hpi m t ht⟩) ∧
      ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
        Adapted F E hdeg hres pi hpi ψ m β ξ I χ ∧ IsInduced I χ ρ := by
  let W := weightSpace ρ H₃ θ
  let J := fieldLayer F E hdeg hres pi hpi h hh
  letI : FiniteDimensional ℂ W :=
    finite_simple_space F E hdeg hres pi hpi m ψ hψ β hβ θ hs.1 ρ hρ
  obtain ⟨Λ, hΛ, hi, hind⟩ := simple_type_space F E hdeg hres pi hpi m hm hp ψ hψ β hβ θ hs.1
    h hh (by omega) ρ hρ hocc
  have hd (g : Group3 F) (hg : g ∈ U F ((h : ℤ)+1) (by omega)) (v : W) :
      Λ ⟨g, U_le_layer F E hdeg hres pi hpi h hh (U_antitone F _ _ (le_add_of_nonneg_right zero_le_one) hg)⟩ v =
        (ψ.character (B₃ * (g.val-1)).trace : ℂ) • v := by
    have hU : g ∈ U F ((m/2+1 : ℕ) : ℤ) (by omega) := U_antitone F _ _ (by omega) hg
    have hg' := deep_le_simple F E hdeg hres pi hpi m hU
    rw [type_action H₃ J θ ρ Λ hΛ g hg', hs.1 g hU]
  have ha (t : Eˣ) (ht : t ∈ unitFiltration E h) (v : W) :
      Λ ⟨e₃ t, field_mem_layer F E hdeg hres pi hpi h hh t⟩ v =
        (ψ.character (B₃ * ((e₃ t).val-1)).trace : ℂ) • v := by
    have ht' := principal_mem_simple F E hdeg hres pi hpi m t (unitFiltration_antitone E hh ht)
    have hu := (embUnit_mem_U_iff F E hdeg hres pi hpi h hh t).mpr ht
    rw [type_action H₃ J θ ρ Λ hΛ _ ht', hs.2 h hh he _ ht' hu]
  have hnd : ¬ 3 ∣ h := by omega
  have hβ' : ord E β = ((-((2*h : ℕ) : ℤ)) : WithTop ℤ) := he ▸ hβ
  have hdim := even_type_dimension F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ' Λ hd ha hi
  obtain ⟨ξ, χ, had, _, hscalar, hrep⟩ :=
    even_adapted_model F E hdeg hres pi hpi h hh ψ hψ hchar hnd β hβ' Λ hdim hd ha V
  refine ⟨ξ, ?_, _, χ, he.symm ▸ had, hrep ρ hind⟩
  intro t ht
  exact hscalar t _ (type_action H₃ J θ ρ Λ hΛ _
    (principal_mem_simple F E hdeg hres pi hpi m t ht)
    (field_mem_layer F E hdeg hres pi hpi h hh t))

/-- Exhaustion in lem:adapted-character-parametrization, for the
prescribed field, simple character, and supercuspidal representation. -/
theorem extract_adapted :
    ∃ ξ : ContinuousQuasiChar E, Agrees F E hdeg hres pi hpi m θ ξ ∧
      ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
        Adapted F E hdeg hres pi hpi ψ m β ξ I χ ∧ IsInduced I χ ρ := by
  rcases Nat.even_or_odd m with ⟨h, he⟩ | ⟨h, he⟩
  · exact extract_even F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ θ hs ρ hρ hocc
      h (by omega) (by omega)
  · exact extract_odd F E hdeg hres pi hpi m hm hp ψ hψ β hβ θ hs ρ hρ hocc h he

omit hρ hocc in
/-- Exactly the supercuspidals containing the fixed adapted character
arise from the field characters extending its principal restriction. -/
theorem adapted_exhaustion :
    IsSupercuspidal ρ ∧ Occurs ρ H₃ θ ↔
    ∃ ξ : ContinuousQuasiChar E, Agrees F E hdeg hres pi hpi m θ ξ ∧
      ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
        Adapted F E hdeg hres pi hpi ψ m β ξ I χ ∧ IsInduced I χ ρ := by
  constructor
  · rintro ⟨hρ, hocc⟩
    exact extract_adapted F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ θ hs ρ hρ hocc
  · rintro ⟨ξ, ha, I, χ, htype, hind⟩
    exact induced_supercuspidal_occurs F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ
      θ hs ξ ha I χ htype ρ hind

/-- The field parameter of this representation is unique once the
adapted stratum and its simple character have been fixed. -/
theorem unique_field_character :
    ∃! ξ : ContinuousQuasiChar E, Agrees F E hdeg hres pi hpi m θ ξ ∧
      ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
        Adapted F E hdeg hres pi hpi ψ m β ξ I χ ∧ IsInduced I χ ρ := by
  obtain ⟨ξ, ha, I, χ, htype, hind⟩ :=
    extract_adapted F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ θ hs ρ hρ hocc
  refine ⟨ξ, ⟨ha, I, χ, htype, hind⟩, ?_⟩
  rintro ξ' ⟨ha', I', χ', htype', hind'⟩
  exact adapted_unique F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ θ hs
    ξ' ha' I' χ' htype' ξ ha I χ htype ρ hind' hind

end
end GL3LLC.AutomorphicCubic
