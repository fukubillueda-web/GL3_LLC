import GL3LLC.DeepSimpleComparison

/-!
# Strict comparison from an occurring simple character

The correction character is trivial at the even jump, so the corrected
quadratic formula gives the adaptedness test for the original simple
character. The field character of the resulting model then satisfies
the strict comparison hypothesis with the same correction.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicComparison

open AutomorphicCubic GodementJacquet CubicWeil Section17Supercuspidal
open CompactLineCriterion CompactInducedLine ArtinTraceCharacter CubicStationaryArithmetic

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (θ : simpleGroup F E hdeg hres pi hpi m →* ℂˣ)
  (hs : Simple F E hdeg hres pi hpi m ψ β θ)

local notation "e₃" => embUnit F E hdeg hres pi hpi

include hψ hβ hs

/-- The correction disappears on the units of depth `m / 2`. -/
theorem simpleAdapted_of_corrected (hchar : residueCharacteristic F = 3)
    (w : ℕ) (hmw : 2 * w < m) (hm3w : m < 3 * w)
    (k : ContinuousQuasiChar E)
    (hk : ∀ j : ℕ, 3 * w - m < j → ∀ u : Eˣ, u ∈ unitFiltration E j → k u = 1)
    (hquad : ∀ (u : Eˣ), u ∈ unitFiltration E (jmin m w) →
      ∀ (hu' : u ∈ unitFiltration E 1),
      θ ⟨e₃ u, principal_mem_simple F E hdeg hres pi hpi m u hu'⟩ * k u =
        ψ.character (Algebra.trace F E (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))) :
    SimpleAdapted F E hdeg hres pi hpi m ψ β θ := by
  apply simpleAdapted_of_quadratic F E hdeg hres pi hpi ψ hψ m β hβ θ hs hchar (m / 2) le_rfl
  intro u hu hu'
  have heq := hquad u (unitFiltration_antitone E (by unfold jmin; omega) hu) hu'
  rwa [hk (m / 2) (by omega) u hu, mul_one] at heq

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  [Algebra.IsSeparable F E]

/-- Apply a fixed strict comparison to the model extracted from the simple character. -/
theorem strict_simple (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
    (hocc : Occurs ρ _ θ) (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
    (w : ℕ) (hmw : 2 * w < m) (hm3w : m < 3 * w)
    (k : ContinuousQuasiChar E)
    (hk : ∀ j : ℕ, 3 * w - m < j → ∀ u : Eˣ, u ∈ unitFiltration E j → k u = 1)
    (hquad : ∀ (u : Eˣ), u ∈ unitFiltration E (jmin m w) →
      ∀ (hu' : u ∈ unitFiltration E 1),
      θ ⟨e₃ u, principal_mem_simple F E hdeg hres pi hpi m u hu'⟩ * k u =
        ψ.character (Algebra.trace F E (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))))
    (hcalc : ∀ ξ : ContinuousQuasiChar E,
      (∀ u : Eˣ, u ∈ unitFiltration E (jmin m w) →
        (ξ * k) u = (traceAddCharData F E ψ).character
          (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) →
      IsMultiplicativeConductor E (ξ * k) (m - w + 1) ∧
      ∀ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
        Adapted F E hdeg hres pi hpi ψ m β ξ I χ →
        ∀ ρ : Representation ℂ (Group3 F) V, IsInduced I χ ρ →
          Matches F E ψ m ξ ρ (sigma F E (ξ * k))) :
    ∃ ξ : ContinuousQuasiChar E, Agrees F E hdeg hres pi hpi m θ ξ ∧
      IsMultiplicativeConductor E (ξ * k) (m - w + 1) ∧
      Matches F E ψ m ξ ρ (sigma F E (ξ * k)) ∧
      ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
        Adapted F E hdeg hres pi hpi ψ m β ξ I χ ∧ IsInduced I χ ρ := by
  have had := simpleAdapted_of_corrected F E hdeg hres pi hpi ψ hψ m β hβ θ hs hchar
    w hmw hm3w k hk hquad
  obtain ⟨ξ, ha, I, χ, htype, hind⟩ :=
    extract_adapted F E hdeg hres pi hpi m (by omega) hp ψ hψ hchar β hβ θ had ρ hρ hocc
  have hξ (u : Eˣ) (hu : u ∈ unitFiltration E (jmin m w)) :
      (ξ * k) u = (traceAddCharData F E ψ).character
        (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)) := by
    have hu' : u ∈ unitFiltration E 1 := unitFiltration_antitone E (by unfold jmin; omega) hu
    change ξ u * k u = _
    rw [ha u hu']
    exact hquad u hu hu'
  obtain ⟨hc, hmatch⟩ := hcalc ξ hξ
  exact ⟨ξ, ha, hc, hmatch I χ htype ρ hind, I, χ, htype, hind⟩

end GL3LLC.CubicComparison
