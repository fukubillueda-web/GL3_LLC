import GL3LLC.AdaptedSubgroups
import GL3LLC.OddTypeLine
import GL3LLC.AdaptedFieldRestriction

/-!
# The adapted character at odd level

At level `2*h + 1` the type is one-dimensional. Its scalar character
agrees with the linear trace phase on the layer of depth `h + 1`.
Restriction to the field gives a continuous quasi-character, and compact
induction of the type agrees with induction of its scalar character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis IwahoriUnits

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (h : ℕ) (β : E) (hβ : ord E β = ((-((2*h+1 : ℕ) : ℤ)) : WithTop ℤ))
  {W : Type} [AddCommGroup W] [Module ℂ W]

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "J₃" => fieldLayer F E hdeg hres pi hpi (h+1) (Nat.succ_pos h)
local notation "U₃" => U F ((h+1 : ℕ) : ℤ) (Int.natCast_pos.mpr (Nat.succ_pos h))
local notation "i₃" => U_le_layer F E hdeg hres pi hpi (h+1) (Nat.succ_pos h)

include hψ hβ in
/-- Extract the adapted inducing character from a one-dimensional odd type. -/
theorem odd_adapted_model (V : Type) [AddCommGroup V] [Module ℂ V]
    (Λ : Representation ℂ J₃ W) (hdim : Module.finrank ℂ W = 1)
    (hact : ∀ g (hg : g ∈ U₃) (w : W), Λ ⟨g, i₃ hg⟩ w =
      (ψ.character (emb F E hdeg hres pi hpi β * (g.val - 1)).trace : ℂ) • w) :
    ∃ ξ : ContinuousQuasiChar E, ∃ χ : J₃ →* ℂˣ,
      Adapted F E hdeg hres pi hpi ψ (2*h+1) β ξ J₃ χ ∧
      (∀ j v, Λ j v = (χ j : ℂ) • v) ∧
      ∀ ρ : Representation ℂ (Group3 F) V, VectorInduction.IsInduced J₃ Λ ρ →
        CompactInducedLine.IsInduced J₃ χ ρ := by
  obtain ⟨χ, hχ, hind⟩ := OddTypeLine.exists_character V J₃ Λ hdim
  obtain ⟨w, hw, _⟩ := finrank_eq_one_iff'.mp hdim
  have hphase (g : Group3 F) (hg : g ∈ U₃) : χ ⟨g, i₃ hg⟩ =
      ψ.character (emb F E hdeg hres pi hpi β * (g.val - 1)).trace := by
    apply Units.ext
    apply smul_left_injective ℂ hw
    exact (hχ _ w).symm.trans (hact g hg w)
  have hd : (2*h+1) / 2 + 1 = h + 1 := by omega
  have hI := field_mem_layer F E hdeg hres pi hpi (h+1) (Nat.succ_pos h)
  have hlin (t : Eˣ) (ht : t ∈ unitFiltration E ((2*h+1)/2+1)) :
      χ ⟨e₃ t, hI t⟩ =
        ψ.character (emb F E hdeg hres pi hpi β * ((e₃ t).val - 1)).trace := by
    rw [hd] at ht
    exact hphase _ ((IwahoriPlaneField.embUnit_mem_U_iff F E hdeg hres pi hpi
      (h+1) (Nat.succ_pos h) t).mpr ht)
  obtain ⟨ξ, hξ⟩ := exists_field_restriction F E hdeg hres pi hpi ψ hψ (2*h+1)
    β hβ J₃ χ hI hlin
  refine ⟨ξ, χ, ⟨fun t => ⟨hI t, hξ t⟩, ?_, ?_⟩, hχ, hind⟩
  · intro _
    simp only [hd]
    exact ⟨layer_decomp F E hdeg hres pi hpi (h+1) (Nat.succ_pos h), i₃, hphase⟩
  · intro k _ hk
    omega

/-- The quasi-character in the odd model is the scalar action of the field. -/
theorem odd_field_action (ξ : ContinuousQuasiChar E) (χ : J₃ →* ℂˣ)
    (had : Adapted F E hdeg hres pi hpi ψ (2*h+1) β ξ J₃ χ)
    (Λ : Representation ℂ J₃ W) (hΛ : ∀ j v, Λ j v = (χ j : ℂ) • v)
    (t : Eˣ) (v : W) :
    Λ ⟨e₃ t, field_mem_layer F E hdeg hres pi hpi (h+1) (Nat.succ_pos h) t⟩ v =
      (ξ t : ℂ) • v := by
  obtain ⟨_, ht⟩ := had.1 t
  rw [hΛ, ht]

end GL3LLC.AutomorphicCubic
