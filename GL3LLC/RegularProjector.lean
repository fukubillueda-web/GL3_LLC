import GL3LLC.CompactLineCriterion
import Mathlib.LinearAlgebra.Trace

/-!
# Trace of the sum of character projectors

Average over a finite normal subgroup without dividing by its order.
The resulting operator for a single character has image in the
corresponding weight space and kills every other weight space. A
conjugation-stable collection of these characters therefore selects
whole irreducible representations.
-/

namespace GL3LLC.FiniteIrreducible

open CompactLineCriterion
open scoped Classical

noncomputable section

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

section Weights

variable (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H]

/-- The projector onto one weight, scaled by the order of the subgroup. -/
def weightSum (χ : H →* ℂˣ) : Module.End ℂ V :=
  ∑ h : H, (χ h : ℂ)⁻¹ • ρ h.val

theorem weightSum_apply (χ : H →* ℂˣ) (v : V) :
    weightSum ρ H χ v = ∑ h : H, (χ h : ℂ)⁻¹ • ρ h.val v := by
  simp only [weightSum, LinearMap.sum_apply, LinearMap.smul_apply]

theorem weightSum_eigen (χ : H →* ℂˣ) (v : V) : Eigen ρ H χ (weightSum ρ H χ v) := by
  intro k
  rw [weightSum_apply, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ ?_
  intro h
  change ρ k.val ((χ h : ℂ)⁻¹ • ρ h.val v) =
    (χ k : ℂ) • ((χ (k*h) : ℂ)⁻¹ • ρ (k*h).val v)
  rw [map_smul, Subgroup.coe_mul, map_mul ρ, Module.End.mul_apply, map_mul χ,
    Units.val_mul, smul_smul, mul_inv, mul_inv_cancel_left₀ (χ k).ne_zero]

theorem weightSum_self (χ : H →* ℂˣ) (v : V) (hv : Eigen ρ H χ v) :
    weightSum ρ H χ v = (Nat.card H : ℂ) • v := by
  rw [weightSum_apply]
  unfold Eigen at hv
  simp only [hv, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]

theorem weightSum_other (χ η : H →* ℂˣ) (hne : χ ≠ η) (v : V) (hv : Eigen ρ H η v) :
    weightSum ρ H χ v = 0 := by
  have hη : Eigen ρ H η (weightSum ρ H χ v) := by
    intro k
    rw [weightSum_apply, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [hv h, map_smul, map_smul, hv k, smul_comm (η k : ℂ), smul_comm (η k : ℂ)]
  by_contra hw
  apply hne
  apply MonoidHom.ext
  intro k
  apply Units.ext
  apply smul_left_injective ℂ hw
  exact ((weightSum_eigen ρ H χ v) k).symm.trans (hη k)

/-- The summed operator acts as the order of the subgroup on any selected weight. -/
theorem weightSum_selected (S : Set (H →* ℂˣ)) [Fintype S]
    (χ : H →* ℂˣ) (hχ : χ ∈ S) (v : V) (hv : Eigen ρ H χ v) :
    (∑ η : S, weightSum ρ H η.val) v = (Nat.card H : ℂ) • v := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem (⟨χ,hχ⟩ : S) (Finset.mem_univ _)]
  · exact weightSum_self ρ H χ v hv
  · intro η _ hne
    exact weightSum_other ρ H η.val χ (fun he => hne (Subtype.ext he)) v hv

end Weights

/-- A subspace containing the orbit of a nonzero vector is the entire space. -/
private theorem orbit_top (ρ : Representation ℂ G V) (hi : ρ.IsIrreducible)
    (W : Submodule ℂ V) (v : V) (hv : v ≠ 0) (h : ∀ g, ρ g v ∈ W) : W = ⊤ := by
  let M : Submodule ℂ V := ⨅ g : G, W.comap (ρ g)
  have hm (x : V) : x ∈ M ↔ ∀ g : G, ρ g x ∈ W := by
    simp only [M, Submodule.mem_iInf, Submodule.mem_comap]
  have hs (g : G) (x : V) (hx : x ∈ M) : ρ g x ∈ M := by
    apply (hm _).mpr
    intro k
    rw [← Module.End.mul_apply, ← map_mul]
    exact (hm x).mp hx (k*g)
  let L : Subrepresentation ρ := ⟨M,fun g _ hx => hs g _ hx⟩
  have hne : L ≠ ⊥ := by
    intro he
    exact ((Submodule.ne_bot_iff M).mpr ⟨v,(hm v).mpr h,hv⟩)
      (congrArg Subrepresentation.toSubmodule he)
  have htop : M = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((hi.eq_bot_or_eq_top L).resolve_left hne)
  exact top_unique fun x hx => by
    simpa using (hm x).mp (htop.symm ▸ hx) 1

/-- The sum over a conjugation-stable family selects an entire irreducible block. -/
theorem projector_eq (ρ : Representation ℂ G V) (hi : ρ.IsIrreducible)
    (H : Subgroup G) [H.Normal] [Fintype H] (S : Set (H →* ℂˣ)) [Fintype S]
    (hs : ∀ χ ∈ S, ∀ g : G, ∃ χ' ∈ S, ∀ k : H, χ' k = χ (conjK H g k)) :
    (∑ χ : S, weightSum ρ H χ.val) =
      if ∃ χ ∈ S, Occurs ρ H χ then (Nat.card H : ℂ) • (1 : Module.End ℂ V) else 0 := by
  split
  · rename_i h
    obtain ⟨χ,hχ,v,hv,he⟩ := h
    apply sub_eq_zero.mp
    apply LinearMap.ker_eq_top.mp
    refine orbit_top ρ hi _ v hv ?_
    intro g
    obtain ⟨η,hη,hconj⟩ := hs χ hχ g⁻¹
    have hw : Eigen ρ H η (ρ g v) := by
      intro k
      rw [hconj]
      simpa only [inv_inv] using translate_eigen ρ H χ v he g⁻¹ k
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      weightSum_selected ρ H S η hη _ hw, sub_self]
  · rename_i h
    apply Finset.sum_eq_zero
    intro χ _
    apply LinearMap.ext
    intro v
    change weightSum ρ H χ.val v = 0
    by_contra hv
    exact h ⟨χ.val,χ.property,_,hv,weightSum_eigen ρ H χ.val v⟩

theorem projector_trace [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hi : ρ.IsIrreducible) (H : Subgroup G) [H.Normal] [Fintype H]
    (S : Set (H →* ℂˣ)) [Fintype S]
    (hs : ∀ χ ∈ S, ∀ g : G, ∃ χ' ∈ S, ∀ k : H, χ' k = χ (conjK H g k)) :
    (∑ χ : S, ∑ h : H, (χ.val h : ℂ)⁻¹ * LinearMap.trace ℂ V (ρ h.val)) =
      if ∃ χ ∈ S, Occurs ρ H χ then
        (Nat.card H : ℂ) * (Module.finrank ℂ V : ℂ) else 0 := by
  simpa only [weightSum, map_sum, map_smul, smul_eq_mul, apply_ite (LinearMap.trace ℂ V),
    LinearMap.trace_one, map_zero] using
      congrArg (LinearMap.trace ℂ V) (projector_eq ρ hi H S hs)

end
end GL3LLC.FiniteIrreducible
