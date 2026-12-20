import GL3LLC.LaurentTraceFormula
import GL3LLC.BoundaryModelScale
import GL3LLC.SimpleAdaptedRestriction
import GL3LLC.InduceSimpleCharacter

/-!
# The Laurent unit rule and the adapted inducing line

The logarithmic residue computes the field trace phase for every
cubic Laurent embedding. Both parity cases therefore identify the
unit rule with the existence of an adapted character. Compact
induction gives a supercuspidal representation of the prescribed
Swan conductor.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.LaurentEmbedding.Extension

open Fourier WittPolar AutomorphicCubic GodementJacquet CompactInducedLine
open Section17Supercuspidal Section17ClassicalDepth

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (β : k⸨X⸩) (ξ : ContinuousQuasiChar k⸨X⸩)

local notation "E" => Extension T hT

include h3

/-- The ring-theoretic trace phase on the actual parameter field is the
logarithmic Laurent phase. This includes purely inseparable embeddings. -/
theorem unitRule_iff :
    UnitRule m T β ξ ↔
      ∀ u ∈ unitFiltration E ((m+1)/2), ξ u = (laurentPsi k).character
        (Algebra.trace k⸨X⸩ E (identify T hT β * ((u : E)-1))) := by
  have h (u : k⸨X⸩ˣ) :
      (laurentPsi k).character (Algebra.trace k⸨X⸩ E
        (identify T hT (β * ((u : k⸨X⸩)-1)))) =
      (laurentPsi k).character (traceWeight T β * ((u : k⸨X⸩)-1)) := by
    rw [trace_phase T hT h3,traceWeight,traceWeight]
    congr 1
    ring
  constructor
  · intro hr u hu
    exact (hr u hu).trans (h u).symm
  intro hr u hu
  exact (hr u hu).trans (h u)

variable (hm : 0 < m) (hp : ¬ 3 ∣ m) (hβ : ord k⸨X⸩ β = ↑(-(m:ℤ)))
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)

local notation "deg" => cubic_degree T hT h3
local notation "res" => residue T hT
local notation "π" => uniformizer T hT
local notation "hπ" => uniformizer_isUniformizer T hT
local notation "ψ" => laurentPsi k

include hm hβ

/-- The restriction of any adapted inducing line gives the Laurent
unit rule, independently of the chosen uniformizer basis. -/
theorem unitRule_of_adapted_at (p : ringOfIntegers E)
    (hp' : (ValuativeRel.valuation E).IsUniformizer (p:E))
    (ha : Adapted k⸨X⸩ E deg res p hp' ψ m (identify T hT β) ξ I χ) :
    UnitRule m T β ξ := by
  obtain ⟨hle,hs,hξ⟩ := simple_adapted_restriction k⸨X⸩ E deg res p hp'
    m hm ψ (laurentPsi_conductor k) (ringChar.eq _ 3) (identify T hT β) hβ ξ I χ ha
  have hag : Agrees k⸨X⸩ E deg res p hp' m (χ.comp (Subgroup.inclusion hle)) ξ :=
    fun u hu => (hξ u hu).symm
  rw [unitRule_iff T hT h3]
  intro u hu
  rcases Nat.even_or_odd m with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact agrees_even k⸨X⸩ E deg res p hp' m ψ (identify T hT β) _ hs ξ hag
      j (by omega) (by omega) u (unitFiltration_antitone E (by omega) hu)
  exact agrees_deep k⸨X⸩ E deg res p hp' m ψ (identify T hT β) _ hs ξ hag u
    (unitFiltration_antitone E (by omega) hu)

theorem unitRule_of_adapted
    (ha : Adapted k⸨X⸩ E deg res π hπ ψ m (identify T hT β) ξ I χ) :
    UnitRule m T β ξ :=
  unitRule_of_adapted_at T hT h3 m β ξ hm hβ I χ π hπ ha

include hp

/-- The field rule characterizes the existence of an adapted line
before any facts about compact induction are used. -/
theorem exists_adapted_iff_unitRule :
    (∃ (J : Subgroup (Group3 k⸨X⸩)) (θ : J →* ℂˣ),
      Adapted k⸨X⸩ E deg res π hπ ψ m (identify T hT β) ξ J θ) ↔ UnitRule m T β ξ := by
  constructor
  · rintro ⟨J,θ,ht⟩
    exact unitRule_of_adapted T hT h3 m β ξ hm hβ J θ ht
  intro hξ
  exact adapted_of_phase k⸨X⸩ E deg res π hπ m hm hp ψ (laurentPsi_conductor k)
    (ringChar.eq _ 3) (identify T hT β) hβ ξ ((unitRule_iff T hT h3 m β ξ).mp hξ)

/-- A Laurent unit rule gives the actual compactly induced
supercuspidal representation of Swan conductor m. -/
theorem adapted_of_unitRule (hξ : UnitRule m T β ξ) :
    ∃ (J : Subgroup (Group3 k⸨X⸩)) (θ : J →* ℂˣ),
      Adapted k⸨X⸩ E deg res π hπ ψ m (identify T hT β) ξ J θ ∧
      IsSupercuspidal (rep J θ) ∧ swanConductor k⸨X⸩ (rep J θ) = m := by
  have hc : residueCharacteristic k⸨X⸩ = 3 := ringChar.eq _ 3
  obtain ⟨J,θ,ht⟩ := (exists_adapted_iff_unitRule T hT h3 m β ξ hm hp hβ).mpr hξ
  have hi : IsInduced J θ (rep J θ) := ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩
  have hρ := adapted_supercuspidal k⸨X⸩ E deg res π hπ m hm hp ψ (laurentPsi_conductor k)
    hc (identify T hT β) hβ ξ J θ ht _ hi
  exact ⟨J,θ,ht,hρ,model_swan k⸨X⸩ E deg res π hπ ψ (laurentPsi_conductor k) m hm
    (identify T hT β) hβ ξ J θ ht _ hi hρ hc hp⟩

end GL3LLC.LaurentEmbedding.Extension
