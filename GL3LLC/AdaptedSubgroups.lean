import GL3LLC.TorusProduct
import GL3LLC.IwahoriPlaneNormal
import GL3LLC.IwahoriPlaneQuotient
import GL3LLC.IwahoriPlaneField

/-!
# The two compact-mod-centre subgroups at an even level

The plane character is fixed precisely by Eˣ K in the extended group
Eˣ U. The residue field indexes the right cosets.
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

variable (h : ℕ) (hh : 0 < h)

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "P₃" => planeGroup F E hdeg hres pi hpi h hh
local notation "U₃" => U F (h : ℤ) (Int.natCast_pos.mpr hh)

abbrev fieldLayer : Subgroup (Group3 F) :=
  TorusProduct.prod e₃ U₃ (embUnit_conj_U F E hdeg hres pi hpi _ _)

abbrev evenI : Subgroup (Group3 F) :=
  TorusProduct.prod e₃ P₃ (embUnit_conj_planeGroup F E hdeg hres pi hpi h hh)

local notation "J₃" => fieldLayer F E hdeg hres pi hpi h hh
local notation "I₃" => evenI F E hdeg hres pi hpi h hh

theorem field_mem_layer (t : Eˣ) : e₃ t ∈ J₃ := TorusProduct.mem_prod _ _ _ t
theorem field_mem_evenI (t : Eˣ) : e₃ t ∈ I₃ := TorusProduct.mem_prod _ _ _ t
theorem U_le_layer : U₃ ≤ J₃ := TorusProduct.le_prod _ _ _
theorem plane_le_evenI : P₃ ≤ I₃ := TorusProduct.le_prod _ _ _

theorem evenI_le_layer : I₃ ≤ J₃ := by
  rintro _ ⟨t, k, hk, rfl⟩
  exact ⟨t, k, K_le_U F _ _ _ _ hk, rfl⟩

theorem evenI_decomp (g : Group3 F) (hg : g ∈ I₃) :
    ∃ (t : Eˣ) (k : Group3 F), k ∈ P₃ ∧ g.val = emb F E hdeg hres pi hpi (t : E) * k.val := by
  obtain ⟨t, k, hk, rfl⟩ := hg
  exact ⟨t, k, hk, rfl⟩

theorem layer_decomp (g : Group3 F) (hg : g ∈ J₃) :
    ∃ (t : Eˣ) (k : Group3 F), k ∈ U₃ ∧ g.val = emb F E hdeg hres pi hpi (t : E) * k.val := by
  obtain ⟨t, k, hk, rfl⟩ := hg
  exact ⟨t, k, hk, rfl⟩

theorem plane_normal : ∀ g ∈ J₃, ∀ k ∈ P₃, g*k*g⁻¹ ∈ P₃ := by
  rintro _ ⟨t, g, hg, rfl⟩ k hk
  rw [mul_inv_rev, mul_assoc (e₃ t) g, ← mul_assoc _ g⁻¹, mul_assoc (e₃ t)]
  exact embUnit_conj_planeGroup F E hdeg hres pi hpi h hh t _
    (U_conj_planeGroup F E hdeg hres pi hpi h hh g hg k hk)

local notation "T₃" => planeTransversal F E hdeg hres pi hpi h hh

theorem layer_cover (g : Group3 F) (hg : g ∈ J₃) :
    ∃ z, g * (T₃ z)⁻¹ ∈ I₃ := by
  obtain ⟨t, k, hk, rfl⟩ := hg
  obtain ⟨z, hz⟩ := exists_planeTransversal F E hdeg hres pi hpi h hh k hk
  exact ⟨z, t, _, hz, mul_assoc _ _ _⟩

theorem layer_sep (hchar : residueCharacteristic F = 3) (z w : ResidueField F)
    (he : T₃ z * (T₃ w)⁻¹ ∈ I₃) : z = w := by
  apply planeTransversal_eq F E hdeg hres pi hpi h hh z w
  have ht := planeTransversal_mem F E hdeg hres pi hpi h hh
  exact intersection_mem_K F E hdeg hres pi hpi hchar h hh I₃
    (evenI_decomp F E hdeg hres pi hpi h hh) _ he ((U₃).mul_mem (ht z) ((U₃).inv_mem (ht w)))

open IwahoriQuadraticCharacter
variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (hnd : ¬ 3 ∣ h) (β : E) (hβ : ord E β = ((-((2*h : ℕ) : ℤ)) : WithTop ℤ))

local notation "φ₃" => IwahoriQuadraticCharacter.character F E hdeg hres pi hpi ψ hψ hchar h hh hnd β hβ
local notation "Φ₃" => IwahoriQuadraticCharacter.phase F ψ (emb F E hdeg hres pi hpi β)

theorem phase_conj_field (t : Eˣ) (g : Group3 F) : Φ₃ (e₃ t * g * (e₃ t)⁻¹) = Φ₃ g := by
  unfold IwahoriQuadraticCharacter.phase
  rw [trace_embUnit_conj_sub_one F E hdeg hres pi hpi β t g,
    trace_embUnit_conj_sub_one_sq F E hdeg hres pi hpi β t g]

theorem phase_inv_I (g : Group3 F) (hg : g ∈ I₃) (k : P₃) :
    Φ₃ (g*k.val*g⁻¹) = φ₃ k := by
  obtain ⟨t, u, hu, rfl⟩ := hg
  rw [mul_inv_rev, mul_assoc (e₃ t) u, ← mul_assoc _ u⁻¹, mul_assoc (e₃ t), phase_conj_field]
  let v : P₃ := ⟨u, hu⟩
  change φ₃ (v * k * v⁻¹) = _
  rw [map_mul, map_mul, map_inv, mul_comm (φ₃ v), mul_inv_cancel_right]

theorem phase_moves (g : Group3 F) (hg : g ∈ J₃) (hnot : g ∉ I₃) :
    ∃ k : P₃, Φ₃ (g*k.val*g⁻¹) ≠ φ₃ k := by
  obtain ⟨t, u, hu, rfl⟩ := hg
  have hn : u ∉ P₃ := fun he => hnot ⟨t,u,he,rfl⟩
  obtain ⟨k, hk, _, hne⟩ :=
    nondegenerate F E hdeg hres pi hpi ψ hψ hchar h hh hnd β hβ u hu hn
  refine ⟨⟨k, hk⟩, ?_⟩
  rw [mul_inv_rev, mul_assoc (e₃ t) u, ← mul_assoc _ u⁻¹, mul_assoc (e₃ t), phase_conj_field]
  exact hne

end
end GL3LLC.AutomorphicCubic
