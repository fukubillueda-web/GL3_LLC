import GL3LLC.AutomorphicCharacterModel

/-!
# Restricting the adapted character to the embedded field

The linear trace formula implies triviality on the field units of depth
m + 1. This proves continuity of the restriction without separability
or any continuity hypothesis on the inducing character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open CubicIwahoriBasis GodementJacquet

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))

/-- The matrix phase of a field unit uses the field trace. -/
theorem field_linear_phase (t : Eˣ) :
    ψ.character (emb F E hdeg hres pi hpi β *
      ((embUnit F E hdeg hres pi hpi t).val - 1)).trace =
    ψ.character (Algebra.trace F E (β * ((t : E) - 1))) := by
  rw [← trace_emb F E hdeg hres pi hpi, map_mul, map_sub, map_one, embUnit_val]

variable (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (hI : ∀ t : Eˣ, embUnit F E hdeg hres pi hpi t ∈ I)
  (hlin : ∀ t : Eˣ, t ∈ unitFiltration E (m / 2 + 1) →
    χ ⟨embUnit F E hdeg hres pi hpi t, hI t⟩ =
      ψ.character (emb F E hdeg hres pi hpi β *
        ((embUnit F E hdeg hres pi hpi t).val - 1)).trace)

include hψ hβ hlin

theorem field_restriction_trivial (t : Eˣ) (ht : t ∈ unitFiltration E (m + 1)) :
    χ ⟨embUnit F E hdeg hres pi hpi t, hI t⟩ = 1 := by
  rw [hlin t (unitFiltration_antitone E (by omega) ht),
    field_linear_phase F E hdeg hres pi hpi ψ β]
  have hb : β ∈ lattice E (-(m : ℤ)) := by rw [mem_lattice, hβ]; simp
  have hu := (mem_unitFiltration_succ_iff_sub_mem_lattice E m t).mp ht
  have hx : β * ((t : E) - 1) ∈ lattice E 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, neg_add_cancel_left] using mul_mem_lattice E hb hu
  apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
  rw [← trace_emb F E hdeg hres pi hpi]
  exact IwahoriTraceDual.trace_mem F ((emb_mem_iff F E hdeg hres pi hpi 1 _).mpr hx)

/-- The restriction of the inducing character to the embedded multiplicative
group is a continuous quasi-character. -/
theorem exists_field_restriction :
    ∃ ξ : ContinuousQuasiChar E,
      ∀ t : Eˣ, χ ⟨embUnit F E hdeg hres pi hpi t, hI t⟩ = ξ t := by
  let f : Eˣ →* ℂˣ := χ.comp ((embUnit F E hdeg hres pi hpi).codRestrict I hI)
  have hf : Continuous f := by
    apply continuous_of_continuousAt_one f
    apply (continuousAt_const (y := (1 : ℂˣ))).congr
    apply (unitFiltration_hasBasis_nhds_one E).mem_iff.mpr
    refine ⟨m, trivial, ?_⟩
    intro t ht
    exact (field_restriction_trivial F E hdeg hres pi hpi ψ hψ m β hβ I χ hI hlin t ht).symm
  exact ⟨⟨f, hf⟩, fun _ => rfl⟩

end GL3LLC.AutomorphicCubic
