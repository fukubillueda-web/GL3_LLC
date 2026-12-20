import GL3LLC.AdaptedSubgroups
import GL3LLC.AdaptedFieldRestriction

/-!
# Constructing the adapted character from the field restriction

At odd depth the trace is multiplicative after applying the additive
character, because the cross term has trace in the maximal ideal.
At even depth the plane character has the same field restriction.
In each case the two characters extend uniquely to the product subgroup.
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
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "B₃" => emb F E hdeg hres pi hpi

include hψ

/-- The odd-level character on the positive layer. -/
private theorem odd_phase_mul (h : ℕ) (β : E)
    (hβ : ord E β = ((-((2 * h + 1 : ℕ) : ℤ)) : WithTop ℤ))
    (g k : U F ((h + 1 : ℕ) : ℤ) (Int.natCast_pos.mpr (Nat.succ_pos h))) :
    ψ.character (B₃ β * ((g * k).val.val - 1)).trace =
      ψ.character (B₃ β * (g.val.val - 1)).trace *
      ψ.character (B₃ β * (k.val.val - 1)).trace := by
  have hb : InIwahoriPower F (-((2 * h + 1 : ℕ) : ℤ)) (B₃ β) :=
    (emb_mem_iff F E hdeg hres pi hpi _ _).mpr ((mem_lattice E).mpr hβ.ge)
  have hg := (mem_U F _ _ g.val).mp g.property
  have hk := (mem_U F _ _ k.val).mp k.property
  have ht : ψ.character (B₃ β * ((g.val.val - 1) * (k.val.val - 1))).trace = 1 := by
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    exact lattice_antitone F (by omega) (IwahoriTraceDual.trace_mem F
      (IwahoriTraceDual.mul_mem F hb (IwahoriTraceDual.mul_mem F hg hk)))
  have he : (g * k).val.val - 1 =
      (g.val.val - 1) + (k.val.val - 1) + (g.val.val - 1) * (k.val.val - 1) := by
    rw [Subgroup.coe_mul, Units.val_mul]
    noncomm_ring
  rw [he, mul_add, Matrix.trace_add, ContinuousAddChar.map_add_eq_mul, ht, mul_one,
    mul_add, Matrix.trace_add, ContinuousAddChar.map_add_eq_mul]

/-- The odd character requires only the prescribed linear phase on principal
units of depth h + 1. -/
theorem exists_unique_adapted_odd (h : ℕ) (β : E)
    (hβ : ord E β = ((-((2 * h + 1 : ℕ) : ℤ)) : WithTop ℤ)) (ξ : ContinuousQuasiChar E)
    (hξ : ∀ t ∈ unitFiltration E (h + 1),
      ξ t = ψ.character (Algebra.trace F E (β * ((t : E) - 1)))) :
    ∃! χ : fieldLayer F E hdeg hres pi hpi (h + 1) (by omega) →* ℂˣ,
      Adapted F E hdeg hres pi hpi ψ (2 * h + 1) β ξ _ χ := by
  let H := U F ((h + 1 : ℕ) : ℤ) (by omega)
  let φ : H →* ℂˣ := MonoidHom.mk' (fun g => ψ.character (B₃ β * (g.val.val - 1)).trace)
    (odd_phase_mul F E hdeg hres pi hpi ψ hψ h β hβ)
  have hn := embUnit_conj_U F E hdeg hres pi hpi ((h + 1 : ℕ) : ℤ) (by omega)
  have hinv (t : Eˣ) (k : H) : φ ⟨_, hn t _ k.property⟩ = φ k :=
    congrArg ψ.character (trace_embUnit_conj_sub_one F E hdeg hres pi hpi β t k.val)
  have hagree (t : Eˣ) (ht : e₃ t ∈ H) : ξ t = φ ⟨_, ht⟩ :=
    (hξ t ((embUnit_mem_U_iff F E hdeg hres pi hpi (h + 1) (by omega) t).mp ht)).trans
      (field_linear_phase F E hdeg hres pi hpi ψ β t).symm
  obtain ⟨χ, ⟨ht, hk⟩, hu⟩ := TorusProduct.exists_unique e₃ H hn φ ξ.toMonoidHom hinv hagree
  have hdiv : (2 * h + 1) / 2 = h := by omega
  refine ⟨χ, ⟨fun t => ⟨_, ht t⟩, ?_, ?_⟩, ?_⟩
  · intro _
    simp only [hdiv]
    exact ⟨layer_decomp F E hdeg hres pi hpi (h + 1) (by omega),
      U_le_layer F E hdeg hres pi hpi (h + 1) (by omega), fun k hK => hk ⟨k, hK⟩⟩
  · intro j hj he
    omega
  · intro χ' hχ'
    have hr := hχ'.2.1 (show Odd (2 * h + 1) from ⟨h, rfl⟩)
    simp only [hdiv] at hr
    obtain ⟨_, hK⟩ := hr.2
    exact hu χ' ⟨fun t => (hχ'.1 t).choose_spec, fun k => hK k.val k.property⟩

/-- In the even case the plane restriction and the field character agree
already on the field units of depth h. -/
theorem exists_unique_adapted_even (hchar : residueCharacteristic F = 3)
    (h : ℕ) (hh : 0 < h) (hprime : ¬ 3 ∣ 2 * h) (β : E)
    (hβ : ord E β = ((-((2 * h : ℕ) : ℤ)) : WithTop ℤ)) (ξ : ContinuousQuasiChar E)
    (hξ : ∀ t ∈ unitFiltration E h,
      ξ t = ψ.character (Algebra.trace F E (β * ((t : E) - 1)))) :
    ∃! χ : evenI F E hdeg hres pi hpi h hh →* ℂˣ,
      Adapted F E hdeg hres pi hpi ψ (2 * h) β ξ _ χ := by
  have hnd : ¬ 3 ∣ h := fun hd => hprime (dvd_mul_of_dvd_right hd 2)
  let H := planeGroup F E hdeg hres pi hpi h hh
  let φ := IwahoriQuadraticCharacter.character F E hdeg hres pi hpi ψ hψ hchar h hh hnd β hβ
  have hn := embUnit_conj_planeGroup F E hdeg hres pi hpi h hh
  have hinv (t : Eˣ) (k : H) : φ ⟨_, hn t _ k.property⟩ = φ k :=
    phase_conj_field F E hdeg hres pi hpi ψ β t k.val
  have hagree (t : Eˣ) (ht : e₃ t ∈ H) : ξ t = φ ⟨_, ht⟩ := by
    have hu := (embUnit_mem_planeGroup_iff F E hdeg hres pi hpi hchar h hh t).mp ht
    exact (hξ t hu).trans (phase_field_trace F E hdeg hres pi hpi ψ hψ hchar h hh β hβ t hu).symm
  obtain ⟨χ, ⟨ht, hk⟩, hu⟩ := TorusProduct.exists_unique e₃ H hn φ ξ.toMonoidHom hinv hagree
  refine ⟨χ, ⟨fun t => ⟨_, ht t⟩, ?_, ?_⟩, ?_⟩
  · intro ho
    rw [Nat.odd_iff] at ho
    omega
  · intro j hj he
    have : j = h := by omega
    subst j
    exact ⟨evenI_decomp F E hdeg hres pi hpi h hh, plane_le_evenI F E hdeg hres pi hpi h hh,
      fun k hK => hk ⟨k, hK⟩⟩
  · intro χ' hχ'
    obtain ⟨_, hK⟩ := (hχ'.2.2 h hh rfl).2
    exact hu χ' ⟨fun t => (hχ'.1 t).choose_spec, fun k => hK k.val k.property⟩

end GL3LLC.AutomorphicCubic
