import GL3LLC.LocalRamLow
import GL3LLC.LocalRamLower

/-!
# Tame, totally ramified cubic comparison

The local type construction supplies the inducing representation,
independently of epsilon factors. The comparison first computes every
twist of a minimal pair, then removes scalar leading digits by induction.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam

open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open CubicInductionConstant EpsilonPower AutomorphicCubic CubicIwahoriBasis
open IwahoriUnits Section17IwahoriPowers GodementJacquet IwahoriTopology
open Section17Supercuspidal VectorInduction RankThree CubicStationaryArithmetic
open scoped Classical

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace ClassicalInput

/-- Local simple type attached to a minimal, totally ramified, admissible
pair. Bushnell–Henniart (1996), proof of Prop. (7.1) and (7.8), pp. 142,
145, for the minimal-element formulas. Bushnell–Kutzko (1993), §§5.1–2,
for the Heisenberg representation of dimension [J¹:H¹]^(1/2).
Bushnell–Henniart, *The essentially tame local Langlands correspondence I*
(2005), §2.3, Lemmas 1–3 and Proposition, for the canonical extension and
compact induction.

Here U_E¹ and Fˣ act via ξ. Removing the field character from the
extension on Eˣ leaves p-primary determinant, since both the wild
factor ξ_w and the determinant of the canonical extension have p-power
order. The model uses the basis π², π, 1 of the regular representation.
The scalar subgroup, the index [J¹:H¹] and the triviality of this
normalized determinant on Eˣ are computed separately in Lean. -/
axiom local_type (P : Pair F) (he : ramificationIndex F P.E = 3)
    (hres : residueDegree F P.E = 1)
    (π : ringOfIntegers P.E) (hπ : (ValuativeRel.valuation P.E).IsUniformizer (π:P.E))
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (m : ℕ) (hp : ¬ 3 ∣ m) (hc : IsMultiplicativeConductor P.E P.ξ (m+1))
    (β : P.E) (hβ : ord P.E β = ((-(m:ℤ)):WithTop ℤ))
    (hl : ∀ u ∈ unitFiltration P.E (m/2+1),
      P.ξ u = (traceAddCharData F P.E ψ).character (β*((u:P.E)-1))) :
    ∃ D : Model (F:=F) (E:=P.E) P.degree hres π hπ ψ m β P.ξ,
      (BH.naive F P.parameter).val = D.auto.cls

end ClassicalInput

private theorem residue (P : Pair F) (he : ramificationIndex F P.E = 3) :
    residueDegree F P.E = 1 := by
  have hf := finrank_eq_ramificationIndex_mul_residueDegree F P.E
  rw [P.degree,he] at hf
  omega

set_option maxHeartbeats 700000 in
/-- Every scalar twist, including nonminimal twists of arbitrary conductor. -/
theorem minimal (P : Pair F) (hr : ramificationIndex F P.E = 3)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (m : ℕ) (hp : ¬ 3 ∣ m) (hξ : IsMultiplicativeConductor P.E P.ξ (m+1))
    (ν : ContinuousQuasiChar F) (s : ℂ) :
    (P.parameter.val.twist ν).eps ψ s =
      ((BH.naive F P.parameter).val.twist (discriminantDet F P.E * ν)).eps ψ s := by
  have hres := residue P hr
  have ht : ¬ residueCharacteristic F ∣ 3 := hr ▸ P.tame
  have hE := trace_conductor F P.E (by rwa [P.degree]) ψ hψ
  obtain ⟨β,hβ,hl⟩ := coefficient _ hE _ m (by omega) hξ
  obtain ⟨p,hp'⟩ := exists_ord_eq P.E 1
  let π : ringOfIntegers P.E := ⟨p,(mem_lattice_zero_iff P.E).mp
    (by rw [mem_lattice,hp'];simp)⟩
  have hπ : (ValuativeRel.valuation P.E).IsUniformizer (π:P.E) :=
    (ord_eq_one_iff_isUniformizer P.E p).mp hp'
  obtain ⟨D,hD⟩ := ClassicalInput.local_type P hr hres π hπ ψ hψ m hp hξ β hβ hl
  let μ := canonicalLocalQuasiCharData F ν
  obtain ⟨c,hc⟩ := coefficient_exists F ψ hψ μ
  have ho := shift_order F P.E P.degree hres m hp β hβ ψ μ c hc
  let x := Units.mk0 (β + algebraMap F P.E c) ((ord_ne_top_iff P.E).mp
    (by rw [ho];exact WithTop.coe_ne_top))
  have hx : (x:P.E) = β + algebraMap F P.E c := rfl
  change LocalWeil.epsilon F (MonomialInduction.twist (LocalWeil.induced F P.E P.ξ)
    (LocalWeil.lift F μ.character)) ψ s = _
  rw [CyclicHighNorm.twist_epsilon F P.E ψ μ P.ξ s,hD]
  rcases Nat.even_or_odd (S m (μ.conductor-1)) with hev|hod
  · by_cases hlt : m < 3*(μ.conductor-1)
    · have hs : S m (μ.conductor-1) = 3*(μ.conductor-1) := max_eq_right hlt.le
      obtain ⟨k,hk⟩ := hev
      exact D.compare_high hr ht hψ μ c hc x hx hβ hp hl ((μ.conductor-1)/2) (by omega) hlt s
    · have hs : S m (μ.conductor-1) = m := max_eq_left (le_of_not_gt hlt)
      obtain ⟨h,hh⟩ := hev
      exact D.compare_low (h:=h) (by omega) (by omega) hr ht hψ μ c hc x hx hβ hp hl hs s
  · exact D.compare_odd hr ht hψ μ c hc x hx hβ hp hl _ rfl hod s

private theorem by_conductor (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (s : ℂ) (n : ℕ) (P : Pair F) (hr : ramificationIndex F P.E = 3)
    (hn : IsMultiplicativeConductor P.E P.ξ n) (ν : ContinuousQuasiChar F) :
    (P.parameter.val.twist ν).eps ψ s =
      ((BH.naive F P.parameter).val.twist (discriminantDet F P.E * ν)).eps ψ s := by
  induction n using Nat.strong_induction_on generalizing P ν with
  | h n ih =>
    have hn' : 1 < n := by
      by_contra! h
      have h1 := P.adm.2 (fun u hu _ => hn.trivial u (unitFiltration_antitone P.E h hu))
      omega
    by_cases hm : 3 ∣ n-1
    · obtain ⟨a,ha⟩ := hm
      have hξ : IsMultiplicativeConductor P.E P.ξ (3*a+1) := by
        rwa [show 3*a+1=n by omega]
      have ht : ¬ residueCharacteristic F ∣ Module.finrank F P.E := by
        rw [P.degree,←hr];exact P.tame
      obtain ⟨χ,hχ⟩ := lower hr (residue P hr) ht hψ a (by omega) hξ
      let Q := P.change (P.ξ * χ.compNorm) (LocalPair.adm_twist P χ)
      let μ := canonicalLocalQuasiCharData Q.E Q.ξ
      have hμ : μ.conductor ≤ 3*a := (μ.trivialOnUnitFiltration_iff _).mp hχ
      have hv := ih μ.conductor (by omega) Q hr μ.isConductor (χ⁻¹*ν)
      have he : Q.parameter.val = P.parameter.val.twist χ := LocalPair.parameter_twist P χ _
      have he' : (BH.naive F Q.parameter).val = (BH.naive F P.parameter).val.twist χ :=
        LocalPair.naive_twist P χ _
      rw [he,he',WeilClass.twist_twist,AutoClass.twist_twist,mul_inv_cancel_left,
        mul_left_comm χ (discriminantDet F Q.E),mul_inv_cancel_left] at hv
      exact hv
    · exact minimal P hr ψ hψ (n-1) hm (by rwa [show n-1+1 = n by omega]) ν s

/-- Normalized additive character, every quasicharacter twist and all s.
No normality assumption on the cubic extension. -/
theorem compare (P : Pair F) (hr : ramificationIndex F P.E = 3)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (ν : ContinuousQuasiChar F) (s : ℂ) :
    (P.parameter.val.twist ν).eps ψ s =
      ((BH.naive F P.parameter).val.twist (discriminantDet F P.E * ν)).eps ψ s :=
  by_conductor ψ hψ s _ P hr (canonicalLocalQuasiCharData P.E P.ξ).isConductor ν


end

end GL3LLC.LocalRam
