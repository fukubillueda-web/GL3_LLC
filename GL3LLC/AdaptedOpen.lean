import GL3LLC.AutomorphicCharacterModel
import GL3LLC.IwahoriTopology

/-!
# Openness and fixed vectors of adapted cubic types

The trace formula kills the next Iwahori subgroup after the level m.
Consequently the inducing subgroup and the kernel of its character are
open. The inducing function gives a nonzero vector fixed at depth m + 1
in every realization of the compact induction.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits
open IwahoriTopology CompactInducedLine

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (hm : 0 < m) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ) (hchar : residueCharacteristic F = 3)

include hψ hm hβ htype hchar

theorem adapted_trivial :
    let H := U F ((m : ℤ) + 1) (by omega)
    ∃ hH : H ≤ I, ∀ g (hg : g ∈ H), χ ⟨g, hH hg⟩ = 1 := by
  obtain ⟨hU, hlin⟩ := deep_character F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  have hle := U_antitone F (r := ((m / 2 + 1 : ℕ) : ℤ)) (s := (m : ℤ) + 1)
    (by omega) (by omega) (by omega)
  refine ⟨hle.trans hU, ?_⟩
  intro g hg
  rw [hlin g (hle hg)]
  apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
  have hb : InIwahoriPower F (-(m : ℤ)) (emb F E hdeg hres pi hpi β) :=
    (emb_mem_iff F E hdeg hres pi hpi _ _).mpr ((mem_lattice E).mpr hβ.ge)
  have hx := (mem_U F ((m : ℤ) + 1) (by omega) g).mp hg
  exact lattice_antitone F (by omega) (IwahoriTraceDual.trace_mem F
    (IwahoriTraceDual.mul_mem F hb hx))

theorem adapted_isOpen : IsOpen (I : Set (Group3 F)) := by
  obtain ⟨hH, _⟩ := adapted_trivial F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  exact Subgroup.isOpen_mono hH (isOpen_U F _ _)

theorem adapted_ker_isOpen : IsOpen (χ.ker : Set I) := by
  obtain ⟨hH, htriv⟩ := adapted_trivial F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  let H := U F ((m : ℤ) + 1) (by omega)
  have hle : H.comap I.subtype ≤ χ.ker := by
    intro i hi
    exact MonoidHom.mem_ker.mpr (htriv i.val hi)
  exact Subgroup.isOpen_mono hle
    ((isOpen_U F ((m : ℤ) + 1) (by omega)).preimage continuous_subtype_val)

theorem adapted_exists_fixed {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Group3 F) V) (hind : IsInduced I χ ρ) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ U F ((m : ℤ) + 1) (by omega), ρ g v = v := by
  obtain ⟨hH, htriv⟩ := adapted_trivial F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  obtain ⟨e, he⟩ := hind
  let f : space I χ := ⟨coeff I χ, coeff_mem I χ⟩
  refine ⟨e.symm f, ?_, ?_⟩
  · intro hz
    have hf : f = 0 := e.symm.injective (hz.trans (map_zero e.symm).symm)
    have h0 : coeff I χ 1 = 0 := congrArg (fun v : space I χ => v.val 1) hf
    exact one_ne_zero ((coeff_one I χ).symm.trans h0)
  · intro g hg
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    funext x
    change coeff I χ (x * g) = coeff I χ x
    rw [coeff_mul_right I χ x ⟨g, hH hg⟩, htriv g hg, Units.val_one, mul_one]

end GL3LLC.AutomorphicCubic
