import GL3LLC.AdaptedIntertwining
import GL3LLC.AdaptedConverse
import GL3LLC.SimpleAdaptedRestriction
import GL3LLC.CompactLineCriterion

/-!
# From a field character extending the simple character to compact induction

For `lem:adapted-character-parametrization`, an extension of the field part
has the trace formula at the required depth in each parity. The resulting
inducing character restricts to the specified simple character on all of
its subgroup. Its occurrence follows from the function supported on the
identity coset in compact induction.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CompactInducedLine

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The inducing line occurs in every realization of its compact induction. -/
theorem occurs (I : Subgroup G) (χ : I →* ℂˣ)
    (ρ : Representation ℂ G V) (hind : IsInduced I χ ρ) :
    CompactLineCriterion.Occurs ρ I χ := by
  obtain ⟨e, he⟩ := hind
  let f : space I χ := ⟨coeff I χ, coeff_mem I χ⟩
  refine ⟨e.symm f, ?_, fun i => ?_⟩
  · intro hz
    have hf := congrArg e hz
    rw [LinearEquiv.apply_symm_apply, map_zero] at hf
    have h : coeff I χ 1 = 0 := congrArg (fun w : space I χ => w.val 1) hf
    exact one_ne_zero ((coeff_one I χ).symm.trans h)
  · apply e.injective
    rw [he, map_smul, LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    funext g
    exact (coeff_mul_right I χ g i).trans (mul_comm _ _)

end GL3LLC.CompactInducedLine

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis IwahoriUnits IwahoriPlaneField
open CompactInducedLine CompactLineCriterion Section17Supercuspidal

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (m : ℕ)

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "H₃" => simpleGroup F E hdeg hres pi hpi m

/-- The field quasi-character extends the restriction of the simple
character to the principal field units. -/
def Agrees (θ : H₃ →* ℂˣ) (ξ : ContinuousQuasiChar E) : Prop :=
  ∀ (t : Eˣ) (ht : t ∈ unitFiltration E 1),
    ξ t = θ ⟨e₃ t, principal_mem_simple F E hdeg hres pi hpi m t ht⟩

variable (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (θ : simpleGroup F E hdeg hres pi hpi m →* ℂˣ) (hs : SimpleAdapted F E hdeg hres pi hpi m ψ β θ)
  (ξ : ContinuousQuasiChar E) (ha : Agrees F E hdeg hres pi hpi m θ ξ)

include hs ha in
/-- The simple character gives the field trace formula on the deep units. -/
theorem agrees_deep (t : Eˣ) (ht : t ∈ unitFiltration E (m / 2 + 1)) :
    ξ t = ψ.character (Algebra.trace F E (β * ((t : E) - 1))) := by
  have hu := (embUnit_mem_U_iff F E hdeg hres pi hpi (m / 2 + 1) (by omega) t).mpr ht
  exact (ha t (unitFiltration_antitone E (by omega) ht)).trans
    ((hs.1 _ hu).trans (field_linear_phase F E hdeg hres pi hpi ψ β t))

include hs ha in
/-- Adaptedness gives the field formula one layer earlier at an even jump. -/
theorem agrees_even (h : ℕ) (hh : 0 < h) (he : m = 2 * h)
    (t : Eˣ) (ht : t ∈ unitFiltration E h) :
    ξ t = ψ.character (Algebra.trace F E (β * ((t : E) - 1))) := by
  have ht1 := unitFiltration_antitone E (show 1 ≤ h by omega) ht
  have hu := (embUnit_mem_U_iff F E hdeg hres pi hpi h hh t).mpr ht
  exact (ha t ht1).trans ((hs.2 h hh he _ (principal_mem_simple F E hdeg hres pi hpi m t ht1)
    hu).trans (field_linear_phase F E hdeg hres pi hpi ψ β t))

include hm hp hψ hchar hβ hs ha in
/-- Every extension of the field part of the adapted simple character
gives an inducing character, in either parity. -/
theorem exists_adapted_of_agrees :
    ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
      Adapted F E hdeg hres pi hpi ψ m β ξ I χ := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨h, he⟩ := he
    have he' : m = 2 * h := by omega
    have hh : 0 < h := by omega
    have hξ := agrees_even F E hdeg hres pi hpi m ψ β θ hs ξ ha h hh he'
    subst he'
    obtain ⟨χ, hχ⟩ := (exists_unique_adapted_even F E hdeg hres pi hpi ψ hψ hchar
      h hh hp β hβ ξ hξ).exists
    exact ⟨_, χ, hχ⟩
  · obtain ⟨h, rfl⟩ := ho
    have hξ := agrees_deep F E hdeg hres pi hpi (2 * h + 1) ψ β θ hs ξ ha
    rw [show (2 * h + 1) / 2 = h by omega] at hξ
    obtain ⟨χ, hχ⟩ := (exists_unique_adapted_odd F E hdeg hres pi hpi ψ hψ
      h β hβ ξ hξ).exists
    exact ⟨_, χ, hχ⟩

variable (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)

include hm hψ hchar hβ hs ha htype in
/-- Agreement on field units and the common linear trace formula on
the deep layer determine the restriction to the full simple subgroup. -/
theorem restriction_eq_of_agrees :
    ∃ hle : H₃ ≤ I, χ.comp (Subgroup.inclusion hle) = θ := by
  obtain ⟨hle, hdeep, ht⟩ :=
    simple_restriction F E hdeg hres pi hpi m hm ψ hψ hchar β hβ ξ I χ htype
  refine ⟨hle, MonoidHom.ext fun g => ?_⟩
  obtain ⟨g, hg⟩ := g
  obtain ⟨t, u, ht1, hu, rfl⟩ := (mem_simple_iff F E hdeg hres pi hpi m g).mp hg
  let a : H₃ := ⟨e₃ t, principal_mem_simple F E hdeg hres pi hpi m t ht1⟩
  let b : H₃ := ⟨u, deep_le_simple F E hdeg hres pi hpi m hu⟩
  have h₁ : (χ.comp (Subgroup.inclusion hle)) a = θ a := (ht t ht1).trans (ha t ht1)
  have h₂ : (χ.comp (Subgroup.inclusion hle)) b = θ b := (hdeep u hu).trans (hs.1 u hu).symm
  change (χ.comp (Subgroup.inclusion hle)) (a * b) = θ (a * b)
  rw [map_mul, map_mul, h₁, h₂]

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V) (hind : IsInduced I χ ρ)

include hm hψ hchar hβ hs ha htype hind in
/-- Occurrence follows from the inducing vector and the restriction
identity alone. -/
theorem induced_occurs_simple : Occurs ρ H₃ θ := by
  obtain ⟨hle, he⟩ := restriction_eq_of_agrees F E hdeg hres pi hpi m hm ψ hψ hchar
    β hβ θ hs ξ ha I χ htype
  obtain ⟨v, hv, hvχ⟩ := CompactInducedLine.occurs I χ ρ hind
  refine ⟨v, hv, ?_⟩
  rw [← he]
  exact fun k => hvχ (Subgroup.inclusion hle k)

include hm hp hψ hchar hβ hs ha htype hind in
/-- Compact induction from any adapted extension is supercuspidal and
contains the specified simple character. -/
theorem induced_supercuspidal_occurs : IsSupercuspidal ρ ∧ Occurs ρ H₃ θ :=
  ⟨adapted_supercuspidal F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ ξ I χ htype ρ hind,
    induced_occurs_simple F E hdeg hres pi hpi m hm ψ hψ hchar β hβ θ hs ξ ha I χ htype ρ hind⟩

include hm hp hψ hchar hβ hs ha in
/-- The compact induction in the function model realizes the converse
for every choice of extending quasi-character. -/
theorem exists_induction_of_agrees :
    ∃ (J : Subgroup (Group3 F)) (χ₀ : J →* ℂˣ),
      Adapted F E hdeg hres pi hpi ψ m β ξ J χ₀ ∧
      IsSupercuspidal (CompactInducedLine.rep J χ₀) ∧
      Occurs (CompactInducedLine.rep J χ₀) H₃ θ := by
  obtain ⟨J, χ₀, hj⟩ := exists_adapted_of_agrees F E hdeg hres pi hpi m hm hp ψ hψ hchar
    β hβ θ hs ξ ha
  exact ⟨J, χ₀, hj, induced_supercuspidal_occurs F E hdeg hres pi hpi m hm hp ψ hψ hchar
    β hβ θ hs ξ ha J χ₀ hj (CompactInducedLine.rep J χ₀) ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩⟩

end GL3LLC.AutomorphicCubic
