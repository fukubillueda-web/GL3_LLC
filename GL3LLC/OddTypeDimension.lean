import GL3LLC.TorusCommutator
import GL3LLC.OddAdaptedModel
import GL3LLC.PlaneDimension

/-!
# Dimension of the odd cubic type

The prescribed scalar action determines a character on the positive
Iwahori layer. It is invariant under the embedded field, so every
commutator in the extended group belongs to its kernel. Irreducibility
then forces the whole representation to be a line.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis IwahoriUnits CompactLineCriterion

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (h : ℕ) (β : E)
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

local notation "e₃" => embUnit F E hdeg hres pi hpi
local notation "J₃" => fieldLayer F E hdeg hres pi hpi (h+1) (Nat.succ_pos h)
local notation "U₃" => U F ((h+1 : ℕ) : ℤ) (Int.natCast_pos.mpr (Nat.succ_pos h))
local notation "i₃" => U_le_layer F E hdeg hres pi hpi (h+1) (Nat.succ_pos h)

theorem odd_type_dimension (Λ : Representation ℂ J₃ W) (hirr : Λ.IsIrreducible)
    (hact : ∀ g (hg : g ∈ U₃) (w : W), Λ ⟨g, i₃ hg⟩ w =
      (ψ.character (emb F E hdeg hres pi hpi β * (g.val - 1)).trace : ℂ) • w) :
    Module.finrank ℂ W = 1 := by
  letI := PlaneEigenvector.nontrivial_of_irreducible Λ hirr
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  let f (g : U₃) := ψ.character (emb F E hdeg hres pi hpi β * (g.val.val - 1)).trace
  let j := Subgroup.inclusion i₃
  have hf (g : U₃) (w : W) : Λ (j g) w = (f g : ℂ) • w := hact g.val g.property w
  have hmul (g k : U₃) : f (g * k) = f g * f k := by
    apply Units.ext
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← hf, map_mul, map_mul, Module.End.mul_apply, hf k, hf g, Units.val_mul,
      mul_smul, smul_comm]
  let φ : U₃ →* ℂˣ := MonoidHom.mk' f hmul
  have hn := embUnit_conj_U F E hdeg hres pi hpi ((h + 1 : ℕ) : ℤ) (by omega)
  have hφ (t : Eˣ) (k : U₃) : φ ⟨_, hn t _ k.property⟩ = φ k :=
    congrArg ψ.character (trace_embUnit_conj_sub_one F E hdeg hres pi hpi β t k.val)
  let K := (U₃).subgroupOf J₃
  let φ' : K →* ℂˣ := φ.comp (Subgroup.subgroupOfEquivOfLe i₃).toMonoidHom
  have hcomm (a b : J₃) : ∃ k : K, a * b = k.val * (b * a) ∧ φ' k = 1 :=
    TorusProduct.commutator_subgroupOf e₃ U₃ hn φ hφ J₃ le_rfl a a.property b b.property
  have hconj (g : J₃) (k : K) : ∃ u : K, g * k.val * g⁻¹ = u.val ∧ φ' u = φ' k := by
    obtain ⟨u, he, hu⟩ := hcomm g k.val
    refine ⟨u * k, ?_, ?_⟩
    · rw [he, mul_assoc, mul_inv_cancel_right, Subgroup.coe_mul]
    · rw [map_mul, hu, one_mul]
  letI : K.Normal := ⟨fun k hk g => by
    obtain ⟨u, he, _⟩ := hconj g ⟨k, hk⟩
    exact he.symm ▸ u.property⟩
  have hinv (g : J₃) (k : K) : φ' (conjK K g k) = φ' k := by
    obtain ⟨u, he, hu⟩ := hconj g k
    exact (congrArg φ' (show conjK K g k = u from Subtype.ext he)).trans hu
  exact PlaneEigenvector.dimension_one Λ K φ' hirr hinv hcomm
    ⟨v, hv, fun k => hact k.val.val k.property v⟩

end GL3LLC.AutomorphicCubic
