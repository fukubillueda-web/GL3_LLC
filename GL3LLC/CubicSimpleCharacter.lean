import GL3LLC.AdaptedSubgroups

/-!
# The minimal simple-character subgroup in the cubic model

In the regular representation with its chosen chain basis the two
principal subgroups use the same field units and consecutive or equal
Iwahori levels. The inducing character restricts to the required
simple character, and intertwining restricts along this inclusion.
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

local notation "e₃" => embUnit F E hdeg hres pi hpi

abbrev principalProduct (j : ℕ) (hj : 0 < j) : Subgroup (Group3 F) :=
  TorusProduct.prod ((e₃).comp (unitFiltration E 1).subtype)
    (U F (j : ℤ) (by omega))
    (fun t => embUnit_conj_U F E hdeg hres pi hpi _ _ t.val)

abbrev simpleGroup (m : ℕ) := principalProduct F E hdeg hres pi hpi (m/2 + 1) (by omega)

abbrev extendedGroup (m : ℕ) (hm : 0 < m) :=
  fieldLayer F E hdeg hres pi hpi ((m+1)/2) (by omega)

variable (m : ℕ)
local notation "H₃" => simpleGroup F E hdeg hres pi hpi m
local notation "j₃" => (m/2+1 : ℕ)

theorem deep_le_simple : U F (j₃ : ℤ) (Int.natCast_pos.mpr (Nat.succ_pos _)) ≤ H₃ := TorusProduct.le_prod _ _ _

theorem principal_mem_simple (t : Eˣ) (ht : t ∈ unitFiltration E 1) :
    e₃ t ∈ H₃ := TorusProduct.mem_prod ((e₃).comp (unitFiltration E 1).subtype)
      (U F (j₃ : ℤ) (Int.natCast_pos.mpr (Nat.succ_pos _))) (fun s => embUnit_conj_U F E hdeg hres pi hpi _ _ s.val) ⟨t,ht⟩

theorem mem_simple_iff (g : Group3 F) :
    g ∈ H₃ ↔ ∃ (t : Eˣ) (u : Group3 F), t ∈ unitFiltration E 1 ∧
      u ∈ U F (j₃ : ℤ) (Int.natCast_pos.mpr (Nat.succ_pos _)) ∧ g = e₃ t * u := by
  constructor
  · rintro ⟨t, u, hu, he⟩
    exact ⟨t.val, u, t.property, hu, he⟩
  · rintro ⟨t, u, ht, hu, he⟩
    exact ⟨⟨t, ht⟩, u, hu, he⟩

/-- The minimal-element formula from Bus14 §3.2, with the centralizer
equal to the field. -/
def Simple (ψ : LocalAddCharData F) (β : E) (θ : H₃ →* ℂˣ) : Prop :=
  ∀ g (hg : g ∈ U F (j₃ : ℤ) (Int.natCast_pos.mpr (Nat.succ_pos _))),
    θ ⟨g, deep_le_simple F E hdeg hres pi hpi m hg⟩ =
      ψ.character (emb F E hdeg hres pi hpi β * (g.val-1)).trace

/-- The additional condition from BH19Char §2.1 at the only possible
even jump. -/
def SimpleAdapted (ψ : LocalAddCharData F) (β : E) (θ : H₃ →* ℂˣ) : Prop :=
  Simple F E hdeg hres pi hpi m ψ β θ ∧
  ∀ (h : ℕ) (hh : 0 < h), m = 2*h →
    ∀ g (hg : g ∈ H₃), g ∈ U F (h : ℤ) (by omega) →
      θ ⟨g,hg⟩ = ψ.character (emb F E hdeg hres pi hpi β * (g.val-1)).trace

variable (hm : 0 < m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3)
  (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)

include htype in
theorem odd_group (ho : Odd m) : I = fieldLayer F E hdeg hres pi hpi j₃ (by omega) := by
  obtain ⟨hfac, hle, _⟩ := htype.2.1 ho
  apply le_antisymm
  · intro g hg
    obtain ⟨t, k, hk, he⟩ := hfac g hg
    exact ⟨t, k, hk, Units.ext he⟩
  · rintro _ ⟨t, k, hk, rfl⟩
    exact I.mul_mem (htype.1 t).choose (hle hk)

include htype in
theorem even_group (h : ℕ) (hh : 0 < h) (he : m = 2*h) :
    I = evenI F E hdeg hres pi hpi h hh := by
  obtain ⟨hfac, hle, _⟩ := htype.2.2 h hh he
  apply le_antisymm
  · intro g hg
    obtain ⟨t, k, hk, heq⟩ := hfac g hg
    exact ⟨t, k, hk, Units.ext heq⟩
  · rintro _ ⟨t, k, hk, rfl⟩
    exact I.mul_mem (htype.1 t).choose (hle hk)

include hm htype hψ hβ hchar in
theorem simple_restriction :
    ∃ hle : H₃ ≤ I, Simple F E hdeg hres pi hpi m ψ β
      (χ.comp (Subgroup.inclusion hle)) ∧
      ∀ (t : Eˣ) (ht : t ∈ unitFiltration E 1),
        χ ⟨e₃ t, hle (principal_mem_simple F E hdeg hres pi hpi m t ht)⟩ = ξ t := by
  obtain ⟨hd, he⟩ := deep_character F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  have hle : H₃ ≤ I := by
    intro g hg
    obtain ⟨t, u, _, hu, rfl⟩ := (mem_simple_iff F E hdeg hres pi hpi m g).mp hg
    exact I.mul_mem (htype.1 t).choose (hd hu)
  exact ⟨hle, fun g hg => he g hg, fun t _ => (htype.1 t).choose_spec⟩

end
end GL3LLC.AutomorphicCubic
