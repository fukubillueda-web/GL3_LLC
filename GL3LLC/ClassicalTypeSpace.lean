import GL3LLC.ClassicalIntertwining
import GL3LLC.CompactLineCriterion
import GL3LLC.CompactInductionTransitivity

/-!
# The natural representation on the simple-character space

* Bushnell, *Effective local Langlands correspondence*, author draft
  https://maths.dur.ac.uk/events/Meetings/LMS/2011/GRAF11/papers/bushnell.pdf
  §4.3 Classification Theorem (2), p. 11. As in ClassicalIntertwining,
  §§3.1–3.2 and §4.1 (Lemma and Example) identify the simple character
  and its normalizer in the minimal field case. The theorem is used
  before any choice of an adapted inducing line.
* Solleveld, *Pseudo-reductive and quasi-reductive groups over
  non-archimedean local fields*, §4.2, Theorem 4.6, p. 42,
  https://www.math.ru.nl/~solleveld/quasiReductive.pdf
  applied to GL₃. Only admissibility is used.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.ClassicalIntertwining

open AutomorphicCubic GodementJacquet CubicMinimalGenerator
open Section17IwahoriPowers CompactLineCriterion Section17Supercuspidal

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The θ-isotypic subspace in the given representation. -/
def weightSpace (ρ : Representation ℂ G V) (H : Subgroup G) (θ : H →* ℂˣ) : Submodule ℂ V where
  carrier := {v | Eigen ρ H θ v}
  zero_mem' := fun _ => by simp
  add_mem' := fun hu hv k => by rw [map_add, hu k, hv k, smul_add]
  smul_mem' := fun a _ hv k => by rw [map_smul, hv k, smul_comm]

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Admissibility for compact open subgroups, restricted to supercuspidals. -/
axiom admissible (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
    (K : Subgroup (Group3 F)) (hc : IsCompact (K : Set (Group3 F)))
    (ho : IsOpen (K : Set (Group3 F))) : FiniteDimensional ℂ (weightSpace ρ K 1)

/-- Classification theorem for the given occurrence. In particular
the identification of the induced type with the actual weight space
is part of the classical statement. -/
axiom type_space (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (m : ℕ) (hm : 0 < m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
    (hgen : Algebra.adjoin F ({β} : Set E) = ⊤)
    (hc : m.Coprime (ramificationIndex F E))
    (ϖ : F) (hϖ : (ValuativeRel.valuation F).IsUniformizer ϖ)
    (hu : residueMap E (normalized F E hdeg hres m β hβ ϖ hϖ) ≠ 0)
    (hr : Algebra.adjoin (ResidueField F)
      ({residueMap E (normalized F E hdeg hres m β hβ ϖ hϖ)} : Set (ResidueField E)) = ⊤)
    (hpure : ∀ (t : Eˣ) (r : ℤ) (X : Mat F), InIwahoriPower F r X →
      let T := embUnit F E hdeg hres pi hpi t
      InIwahoriPower F r (T.val * X * (T⁻¹).val))
    (θ : simpleGroup F E hdeg hres pi hpi m →* ℂˣ)
    (hθ : Simple F E hdeg hres pi hpi m ψ β θ)
    (j : ℕ) (hj : 0 < j) (hj' : j = (m+1)/2)
    (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
    (hocc : Occurs ρ _ θ) :
    ∃ Λ : Representation ℂ (fieldLayer F E hdeg hres pi hpi j hj) (weightSpace ρ _ θ),
      (∀ g v, (Λ g v).val = ρ g.val v.val) ∧ Λ.IsIrreducible ∧
      VectorInduction.IsInduced _ Λ ρ

end GL3LLC.ClassicalIntertwining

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

open ClassicalIntertwining CubicMinimalGenerator

variable (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3)
  (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  {V : Type} [AddCommGroup V] [Module ℂ V]

open CompactLineCriterion IwahoriTopology

local notation "H₃" => simpleGroup F E hdeg hres pi hpi m

include hψ hβ in
theorem finite_simple_space (θ : H₃ →* ℂˣ) (hθ : Simple F E hdeg hres pi hpi m ψ β θ)
    (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ) :
    FiniteDimensional ℂ (weightSpace ρ H₃ θ) := by
  let K := U F ((m : ℤ) + 1) (by omega)
  letI := admissible F ρ hρ K (isCompact_U F _ _) (isOpen_U F _ _)
  apply Submodule.finiteDimensional_of_le (S₂ := weightSpace ρ K 1)
  intro v hv k
  have hu : k.val ∈ U F ((m / 2 + 1 : ℕ) : ℤ) (by omega) :=
    U_antitone F _ _ (by omega) k.property
  have hh := deep_le_simple F E hdeg hres pi hpi m hu
  have hact : ρ k.val v = (θ ⟨k.val,hh⟩ : ℂ) • v := hv ⟨k.val,hh⟩
  have hz : θ ⟨k.val,hh⟩ = 1 := by
    rw [hθ k.val hu]
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    have hb : InIwahoriPower F (-(m : ℤ)) (emb F E hdeg hres pi hpi β) :=
      (emb_mem_iff F E hdeg hres pi hpi _ _).mpr ((mem_lattice E).mpr hβ.ge)
    have hx := (mem_U F ((m : ℤ) + 1) (by omega) k.val).mp k.property
    exact lattice_antitone F (by omega)
      (IwahoriTraceDual.trace_mem F (IwahoriTraceDual.mul_mem F hb hx))
  rw [hz] at hact
  exact hact

include hm hp hψ hβ in
theorem simple_type_space (θ : H₃ →* ℂˣ) (hθ : Simple F E hdeg hres pi hpi m ψ β θ)
    (j : ℕ) (hj : 0 < j) (hj' : j = (m+1)/2)
    (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
    (hocc : Occurs ρ H₃ θ) :
    ∃ Λ : Representation ℂ (fieldLayer F E hdeg hres pi hpi j hj) (weightSpace ρ H₃ θ),
      (∀ g v, (Λ g v).val = ρ g.val v.val) ∧ Λ.IsIrreducible ∧
      VectorInduction.IsInduced _ Λ ρ := by
  let ϖ : F := integralNorm F E pi
  have hϖ : (ValuativeRel.valuation F).IsUniformizer ϖ := by
    unfold ϖ
    rw [coe_integralNorm]
    exact CubicNormResidue.norm_uniformizer F E hres _ hpi
  exact type_space F E hdeg hres pi hpi m hm ψ hψ β hβ
    (CubicMinimalGenerator.adjoin_eq_top F E hdeg hres m hp β hβ)
    (coprime_ramificationIndex F E hdeg hres m hp) ϖ hϖ
    (residue_ne_zero F E hdeg hres m β hβ ϖ hϖ)
    (residue_adjoin_eq_top F E hdeg hres m β hβ ϖ hϖ)
    (embUnit_conj_layer F E hdeg hres pi hpi) θ hθ j hj hj' ρ hρ hocc

end
end GL3LLC.AutomorphicCubic
