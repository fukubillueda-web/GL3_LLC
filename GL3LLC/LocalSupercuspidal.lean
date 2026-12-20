import GL3LLC.LocalThree
import GL3LLC.LocalRamComparison

/-!
# Local supercuspidal correspondence

The regular-character formula applies also in residue characteristic three.
Away from three we complete the graph using the ramified pair calculation.
In the two remaining cases use the prime-Swan constructions rechecked in LocalThree.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.Direct
open LocalPair LocalWeil CubicInductionConstant

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem pair_match (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (r : TameWeil F) : Match ψ (localEquiv F r).val r.val := by
  obtain ⟨P,rfl⟩ := (BH.induction_parametrization F).1 r
  rcases P.unramified_or_totally_ramified with hu|ht
  · exact (match_unramified P hu ψ hψ).1
  have hr := P.degree
  rw [finrank_eq_ramificationIndex_mul_residueDegree,ht,mul_one] at hr
  refine ⟨localEquiv_scalar _, fun ν s => ?_⟩
  rw [localEquiv_twist, AutoClass.twist_twist]
  exact LocalRam.compare P hr ψ hψ ν s

/-- Local tame correspondence on all admissible pairs. The sign is trivial
for unramified pairs, also in residue characteristic three. -/
theorem tame_factors (P : Pair F) (ν : ContinuousQuasiChar F)
    (φ : LocalAddCharData F) (s : ℂ) (Φ : W F) :
    let r := P.parameter.val
    let a := (BH.naive F (correct P).parameter).val
    (ramificationIndex F P.E = 1 → sign P = 1) ∧
    (localEquiv F (P.change (P.ξ * ν.compNorm) (adm_twist P ν)).parameter).val = a.twist ν ∧
    a.Scalar r.det ∧ (r.twist ν).eps φ s = (a.twist ν).standardEpsilon φ s ∧
    (a.twist ν).standardL s = 1 ∧ (r.twist ν).standardL Φ s = 1 := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  have h := (additive_independence φ ψ _ _).mpr
    ((standardMatch_iff ψ hψ _ _).mpr (pair_match F ψ hψ P.parameter))
  rw [localEquiv_parameter] at h
  refine ⟨fun hu => (match_unramified P hu ψ hψ).2,?_,h.1,h.2 ν s,
    AutoClass.standardL_eq_one _ _,P.parameter.val.standardL_twist ν Φ s⟩
  rw [localEquiv_twist,naive_twist,← localEquiv_parameter,localEquiv_twist,
    AutoClass.twist_twist,AutoClass.twist_twist]
  rw [mul_comm ν]
  rfl

theorem tame_local (hp : residueCharacteristic F ≠ 3) :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  let e := (allWeilEquiv F hp).symm.trans ((localEquiv F).trans (allAutoEquiv F ψ hψ hp))
  apply correspondence_of_graph ψ hψ e.symm
  intro a r
  have m : Match ψ (e r) r := pair_match F ψ hψ ⟨r,r.tame hp⟩
  rw [Equiv.symm_apply_eq]
  exact ⟨fun h => h.unique_auto m hψ, fun h => h.symm ▸ m⟩

theorem characteristic_zero_supercuspidal [CharZero F] :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  by_cases h : residueCharacteristic F = 3
  · haveI : CharP (ResidueField F) 3 := h ▸ (inferInstance : CharP (ResidueField F)
      (residueCharacteristic F))
    exact GL3LLC.DirectCheck.Checked.RankThree.Direct.mixed_local F
  exact tame_local F h

/-- This excludes only equal characteristic three. -/
theorem supercuspidal_of_ne_three (h : ringChar F ≠ 3) :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  by_cases hc : ringChar F = 0
  · haveI : CharP F 0 := hc ▸ (inferInstance : CharP F (ringChar F))
    haveI : CharZero F := CharP.charP_to_charZero F
    exact characteristic_zero_supercuspidal F
  apply tame_local F
  intro he
  have hpos : Nat.Prime (ringChar F) :=
    (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hc
  have hzero : (ringChar F : ringOfIntegers F) = 0 := by
    apply Subtype.ext
    simp
  have hres := congrArg (residueMap F) hzero
  rw [map_natCast, map_zero] at hres
  have hd : residueCharacteristic F ∣ ringChar F :=
    (CharP.cast_eq_zero_iff (ResidueField F) (residueCharacteristic F) _).mp hres
  rw [he] at hd
  exact h (((Nat.dvd_prime hpos).mp hd).resolve_left (by decide)).symm

theorem supercuspidal :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  by_cases h : ringChar F = 3
  · haveI : CharP F 3 := h ▸ (inferInstance : CharP F (ringChar F))
    exact GL3LLC.DirectCheck.Checked.RankThree.Direct.equal_supercuspidal_fourier F
  exact supercuspidal_of_ne_three F h

end GL3LLC.RankThree.Direct
