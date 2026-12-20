import GL3LLC.CubicComparison
import GL3LLC.AdaptedExhaustion

/-!
# The deep comparison from an occurring simple character

The prescribed quadratic restriction becomes linear on the field units
at the even jump. The resulting adapted simple character determines an
inducing model, whose field character inherits the quadratic restriction
and therefore satisfies the deep comparison.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicComparison

open AutomorphicCubic GodementJacquet CubicWeil Section17Supercuspidal
open CompactLineCriterion CompactInducedLine ArtinTraceCharacter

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

/-- At the even jump the quadratic term is integral. Its trace belongs to
the maximal ideal, so the field test for adaptedness holds. -/
theorem simpleAdapted_of_quadratic (hchar : residueCharacteristic F = 3)
    (j : ℕ) (hj : j ≤ m / 2)
    (hquad : ∀ (u : Eˣ), u ∈ unitFiltration E j → ∀ (hu' : u ∈ unitFiltration E 1),
      θ ⟨e₃ u, principal_mem_simple F E hdeg hres pi hpi m u hu'⟩ =
        ψ.character (Algebra.trace F E (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))) :
    SimpleAdapted F E hdeg hres pi hpi m ψ β θ := by
  apply simpleAdapted_of_field_trace F E hdeg hres pi hpi m ψ hψ β hβ θ hs
  intro h hh he t ht
  have h2F : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2 : ord E (2 : E) = 0 := by
    rw [← map_ofNat (algebraMap F E) 2, ord_algebraMap, h2F, smul_zero]
  have ht' : (t : E) - 1 ∈ lattice E (h : ℤ) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    exact (mem_unitFiltration_succ_iff_sub_mem_lattice E n t).mp ht
  have hq : ψ.character (-(Algebra.trace F E (β * (((t : E) - 1) ^ 2 / 2)))) = 1 := by
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    apply neg_mem_lattice F
    apply CubicWildDifferent.trace_integral F E hdeg hres hchar pi hpi
    have hb : β ∈ lattice E (-(m : ℤ)) := (mem_lattice E).mpr hβ.ge
    rw [← mul_div_assoc, div_mem_lattice_iff E 2 _ 0 0 h2, pow_two]
    exact lattice_antitone E (by omega) (mul_mem_lattice E hb (mul_mem_lattice E ht' ht'))
  rw [hquad t (unitFiltration_antitone E (by omega) ht) (unitFiltration_antitone E hh ht),
    mul_sub, map_sub, sub_eq_add_neg, ContinuousAddChar.map_add_eq_mul, hq, mul_one]

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

/-- Deep comparison with an occurring simple character as the input. -/
theorem deep_simple (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
    (hocc : Occurs ρ _ θ) (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
    (w : ℕ) (hdeep : 3 * w < m)
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (hquad : ∀ (u : Eˣ), u ∈ unitFiltration E ((m + 1 - w) / 2) →
      ∀ (hu' : u ∈ unitFiltration E 1),
      θ ⟨e₃ u, principal_mem_simple F E hdeg hres pi hpi m u hu'⟩ =
        ψ.character (Algebra.trace F E (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))) :
    ∃ ξ : ContinuousQuasiChar E, Agrees F E hdeg hres pi hpi m θ ξ ∧
      IsMultiplicativeConductor E ξ (m - w + 1) ∧ Matches F E ψ m ξ ρ (sigma F E ξ) ∧
      ∃ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
        Adapted F E hdeg hres pi hpi ψ m β ξ I χ ∧ IsInduced I χ ρ := by
  have hw := CubicWildDifferent.w_pos F E hdeg hres hchar w pi hpi hderiv
  have had := simpleAdapted_of_quadratic F E hdeg hres pi hpi ψ hψ m β hβ θ hs hchar
    ((m + 1 - w) / 2) (by omega) hquad
  obtain ⟨ξ, ha, I, χ, htype, hind⟩ :=
    extract_adapted F E hdeg hres pi hpi m (by omega) hp ψ hψ hchar β hβ θ had ρ hρ hocc
  have hξ (u : Eˣ) (hu : u ∈ unitFiltration E ((m + 1 - w) / 2)) :
      ξ u = (traceAddCharData F E ψ).character (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)) := by
    have hu' : u ∈ unitFiltration E 1 := unitFiltration_antitone E (by omega) hu
    exact (ha u hu').trans (hquad u hu hu')
  obtain ⟨hc, hmatch⟩ := deep F E hdeg hres pi hpi ψ hψ m β hβ ξ I χ htype ρ hind
    hchar hp w hdeep hderiv hξ
  exact ⟨ξ, ha, hc, hmatch, I, χ, htype, hind⟩

end GL3LLC.CubicComparison
