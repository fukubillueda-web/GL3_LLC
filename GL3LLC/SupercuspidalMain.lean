import GL3LLC.MixedCorrespondence
import GL3LLC.RankThreeAdditive
import GL3LLC.AdmissiblePairClasses

/-!
# The supercuspidal correspondence outside characteristic three

The two constructions apply on complementary residue characteristics
when the field has characteristic zero. The prime-to-three construction
also works in positive characteristic different from three.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A single equivalence has the required graph for every nontrivial
additive character and commutes with all character twists. -/
def Correspondence (e : AutoClass F ≃ WeilClass F) : Prop :=
  (∀ (ψ : LocalAddCharData F) (a : AutoClass F) (r : WeilClass F),
    StandardMatch ψ a r ↔ e a = r) ∧
  ∀ (a : AutoClass F) (ν : ContinuousQuasiChar F), e (a.twist ν) = (e a).twist ν

variable {F}

theorem correspondence_of_graph (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (e : AutoClass F ≃ WeilClass F) (h : ∀ a r, Match ψ a r ↔ e a = r) :
    ∃! f : AutoClass F ≃ WeilClass F, Correspondence F f := by
  refine ⟨e,⟨?_,?_⟩,?_⟩
  · intro φ a r
    exact (additive_independence φ ψ a r).trans ((standardMatch_iff ψ hψ a r).trans (h a r))
  · intro a ν
    exact (h _ _).mp (((h a (e a)).mpr rfl).twist ν)
  · intro f hf
    apply Equiv.ext
    intro a
    exact (hf.1 ψ a _).mp ((standardMatch_iff ψ hψ a _).mpr ((h a _).mpr rfl))

theorem Correspondence.twisted_factors {e : AutoClass F ≃ WeilClass F}
    (he : Correspondence F e) (a : AutoClass F) (ν : ContinuousQuasiChar F)
    (ψ : LocalAddCharData F) (s : ℂ) (Φ : LocalWeil.W F) :
    a.Scalar (e a).det ∧ ((e a).twist ν).eps ψ s = (a.twist ν).standardEpsilon ψ s ∧
    (a.twist ν).standardL s = 1 ∧ ((e a).twist ν).standardL Φ s = 1 := by
  have h := (he.1 ψ a (e a)).mpr rfl
  exact ⟨h.1,h.2 ν s,standardL_twist a (e a) ν Φ s⟩

theorem Correspondence.twisted_swan {e : AutoClass F ≃ WeilClass F}
    (he : Correspondence F e) (a : AutoClass F) (ν : ContinuousQuasiChar F) :
    ((e a).twist ν).swan = (a.twist ν).swan := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  have h := (standardMatch_iff ψ hψ a _).mp ((he.1 ψ a (e a)).mpr rfl)
  exact h.twisted_swan hψ ν

variable (F)

theorem mixed_supercuspidal [CharZero F] [CharP (ResidueField F) 3] :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  obtain ⟨ψ,hψ,hψ₀⟩ := CubicResidueData.exists_normalized_psi F
  obtain ⟨e,⟨h,_⟩,_⟩ := mixed_correspondence ψ hψ hψ₀
  exact correspondence_of_graph ψ hψ e h

theorem tame_supercuspidal (hp : residueCharacteristic F ≠ 3) :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨e,h,_,_⟩ := prime_to_three_supercuspidal ψ hψ hp
  apply correspondence_of_graph ψ hψ e.symm
  intro a r
  exact (h r a).trans (eq_comm.trans e.symm_apply_eq.symm)

theorem characteristic_zero_supercuspidal [CharZero F] :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  by_cases h : residueCharacteristic F = 3
  · haveI : CharP (ResidueField F) 3 := h ▸ (inferInstance : CharP (ResidueField F)
      (residueCharacteristic F))
    exact mixed_supercuspidal F
  exact tame_supercuspidal F h

/-- This excludes only equal characteristic three. -/
theorem supercuspidal_of_ne_three (h : ringChar F ≠ 3) :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  by_cases hc : ringChar F = 0
  · haveI : CharP F 0 := hc ▸ (inferInstance : CharP F (ringChar F))
    haveI : CharZero F := CharP.charP_to_charZero F
    exact characteristic_zero_supercuspidal F
  apply tame_supercuspidal F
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

end GL3LLC.RankThree
