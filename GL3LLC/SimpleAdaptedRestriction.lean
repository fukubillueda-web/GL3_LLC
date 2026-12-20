import GL3LLC.CubicSimpleCharacter

/-!
# Adaptedness on the simple-character subgroup

At an even jump, a simple character already has the linear trace formula
on the next Iwahori layer. It suffices to test that formula on the field
units at the jump. For the restriction of the adapted inducing character
this follows from the disappearance of the quadratic term on the field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits IwahoriPlaneField

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (m : ℕ) (hm : 0 < m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3)
  (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "B₃" => emb F E hdeg hres pi hpi β
local notation "H₃" => simpleGroup F E hdeg hres pi hpi m

include hψ hβ in
private theorem simple_phase_mul (h : ℕ) (hh : 0 < h) (he : m = 2 * h)
    (g u : Group3 F) (hg : g ∈ U F (h : ℤ) (by omega))
    (hu : u ∈ U F ((m / 2 + 1 : ℕ) : ℤ) (by omega)) :
    ψ.character (B₃ * ((g * u).val - 1)).trace =
      ψ.character (B₃ * (g.val - 1)).trace * ψ.character (B₃ * (u.val - 1)).trace := by
  have hb : InIwahoriPower F (-(m : ℤ)) B₃ :=
    (emb_mem_iff F E hdeg hres pi hpi _ _).mpr ((mem_lattice E).mpr hβ.ge)
  have ht : ψ.character (B₃ * ((g.val - 1) * (u.val - 1))).trace = 1 := by
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    exact lattice_antitone F (by omega) (IwahoriTraceDual.trace_mem F
      (IwahoriTraceDual.mul_mem F hb (IwahoriTraceDual.mul_mem F
        ((mem_U F _ _ g).mp hg) ((mem_U F _ _ u).mp hu))))
  have hid : (g * u).val - 1 =
      (g.val - 1) + (u.val - 1) + (g.val - 1) * (u.val - 1) := by
    rw [Units.val_mul]
    noncomm_ring
  rw [hid, mul_add, Matrix.trace_add, ContinuousAddChar.map_add_eq_mul, ht, mul_one,
    mul_add, Matrix.trace_add, ContinuousAddChar.map_add_eq_mul]

include hψ hβ in
/-- Testing adaptedness of a simple character on the field units suffices. -/
theorem simpleAdapted_of_field (θ : H₃ →* ℂˣ) (hs : Simple F E hdeg hres pi hpi m ψ β θ)
    (hfield : ∀ (h : ℕ) (hh : 0 < h), m = 2 * h → ∀ (t : Eˣ) (ht : t ∈ unitFiltration E h),
      θ ⟨e₃ t, principal_mem_simple F E hdeg hres pi hpi m t
        (unitFiltration_antitone E (by omega) ht)⟩ =
        ψ.character (B₃ * ((e₃ t).val - 1)).trace) :
    SimpleAdapted F E hdeg hres pi hpi m ψ β θ := by
  refine ⟨hs, ?_⟩
  intro h hh he g hg hgU
  obtain ⟨t, u, ht, hu, rfl⟩ := (mem_simple_iff F E hdeg hres pi hpi m g).mp hg
  have hu' : u ∈ U F (h : ℤ) (by omega) := U_antitone F _ _ (by omega) hu
  have ht' : e₃ t ∈ U F (h : ℤ) (by omega) := by
    simpa only [mul_inv_cancel_right] using
      (U F (h : ℤ) (by omega)).mul_mem hgU ((U F _ _).inv_mem hu')
  have htE := (embUnit_mem_U_iff F E hdeg hres pi hpi h hh t).mp ht'
  have hsplit : (⟨e₃ t * u, hg⟩ : H₃) =
      ⟨e₃ t, principal_mem_simple F E hdeg hres pi hpi m t ht⟩ *
        (⟨u, deep_le_simple F E hdeg hres pi hpi m hu⟩ : H₃) := rfl
  rw [hsplit, map_mul, hfield h hh he t htE, hs u hu,
    simple_phase_mul F E hdeg hres pi hpi m ψ hψ β hβ h hh he _ _ ht' hu]

include hψ hβ in
/-- The same test expressed with the field trace. -/
theorem simpleAdapted_of_field_trace (θ : H₃ →* ℂˣ)
    (hs : Simple F E hdeg hres pi hpi m ψ β θ)
    (hfield : ∀ (h : ℕ) (hh : 0 < h), m = 2 * h → ∀ (t : Eˣ) (ht : t ∈ unitFiltration E h),
      θ ⟨e₃ t, principal_mem_simple F E hdeg hres pi hpi m t
        (unitFiltration_antitone E (by omega) ht)⟩ =
        ψ.character (Algebra.trace F E (β * ((t : E) - 1)))) :
    SimpleAdapted F E hdeg hres pi hpi m ψ β θ := by
  apply simpleAdapted_of_field F E hdeg hres pi hpi m ψ hψ β hβ θ hs
  intro h hh he t ht
  rw [hfield h hh he t ht, ← trace_emb F E hdeg hres pi hpi, map_mul, map_sub,
    map_one, embUnit_val]

variable (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)

include hm htype hψ hβ hchar in
/-- The restriction of an adapted inducing character to H¹ is itself adapted. -/
theorem simple_adapted_restriction :
    ∃ hle : H₃ ≤ I, SimpleAdapted F E hdeg hres pi hpi m ψ β
      (χ.comp (Subgroup.inclusion hle)) ∧
      ∀ (t : Eˣ) (ht : t ∈ unitFiltration E 1),
        χ ⟨e₃ t, hle (principal_mem_simple F E hdeg hres pi hpi m t ht)⟩ = ξ t := by
  obtain ⟨hle, hs, hξ⟩ :=
    simple_restriction F E hdeg hres pi hpi m hm ψ hψ hchar β hβ ξ I χ htype
  refine ⟨hle, simpleAdapted_of_field F E hdeg hres pi hpi m ψ hψ β hβ _ hs ?_, hξ⟩
  intro h hh he t ht
  obtain ⟨hK, hq⟩ := (htype.2.2 h hh he).2
  have hmem := (embUnit_mem_planeGroup_iff F E hdeg hres pi hpi hchar h hh t).mpr ht
  have hβ' : ord E β = ((-((2 * h : ℕ) : ℤ)) : WithTop ℤ) := by rw [← he, hβ]
  exact (hq _ hmem).trans (phase_field F E hdeg hres pi hpi ψ hψ hchar h hh β hβ' t ht)

end GL3LLC.AutomorphicCubic
