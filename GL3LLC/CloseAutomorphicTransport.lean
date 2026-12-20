import GL3LLC.CloseInducedClasses
import GL3LLC.CloseInductionFormula

/-!
# Sharp automorphic transport for prime-to-three Swan exponents

The shifted determinant shell for the twist is determined by the
larger of m and three times the Swan conductor of the character.
It remains strictly within the length 3n of the hereditary order.
The class correspondence here uses only the regular inducing types.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet Section17IwahoriPowers IwahoriNormalizer IwahoriUnits
noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} {C : Proximity F L n}

open RankThree FiniteIrreducible VectorInduction IwahoriInduction
  Section17ClassicalDepth Section17Supercuspidal CubicResidueData

variable [CharP (ResidueField F) 3] [CharP (ResidueField L) 3]
  (C) (m : ℕ) (hlim : m < 3*n) (hm : 0 < m) (hp : ¬ 3 ∣ m)

private theorem conductor_on_induction {π : Fˣ} (A : Irrep (Kbar π m))
    (hρ : IsSupercuspidal (rep (K F) (inflate π m A)))
    (hsw : (compactAuto A hρ).cls.swan = m) (ψ : LocalAddCharData F)
    (hψ : ψ.conductor = -1) (ν : LocalQuasiCharData F) (hp : ¬ 3 ∣ m) :
    swanConductor F (indTwist (inflate π m A) ν) = max m (3*(ν.conductor-1)) := by
  have h := (compactAuto A hρ).cls.prime_twist_swan (by rwa [hsw]) (ringChar.eq _ 3) ψ hψ ν
  rw [hsw,← Auto.cls_twist, Auto.swan_cls _ ψ hψ] at h
  exact h

include hp hm in
theorem compactAuto_factors (A : Irrep (Kbar C.leftUnit m))
    (hi : IsSupercuspidal (rep (K F) (inflate C.leftUnit m A)))
    (hi' : IsSupercuspidal (rep (K L) (inflate C.rightUnit m (push (C.barEquiv m hlim) A))))
    (hsw : (compactAuto A hi).cls.swan = m)
    (hsw' : (compactAuto (push (C.barEquiv m hlim) A) hi').cls.swan = m) :
    C.AutoFactors (compactAuto A hi).cls
      (compactAuto (push (C.barEquiv m hlim) A) hi').cls := by
  refine ⟨C.paired_scalarAt m hlim A hi hi',?_⟩
  intro ψ φ hψ hφ ha ν η hν hη hc s
  let μ := canonicalLocalQuasiCharData F ν
  let μ' := canonicalLocalQuasiCharData L η
  have he : μ'.conductor = μ.conductor := C.compatible_conductor (by omega) hν hc
  let S := max m (3*(μ.conductor-1))
  have hs : S < 3*n := by
    change μ.conductor ≤ n at hν
    unfold S
    omega
  have h1 := conductor_on_induction m A hi hsw ψ hψ μ hp
  have h2 := conductor_on_induction m _ hi' hsw' φ hφ μ' hp
  rw [he] at h2
  rw [← Auto.cls_twist,← Auto.cls_twist,Auto.eps_cls _ ψ hψ,Auto.eps_cls _ φ hφ]
  exact C.induction_epsilon m hlim A ψ φ hψ hφ ha μ μ' hc S (hm.trans_le (le_max_left _ _))
    (le_max_left _ _) hs (le_max_right _ _) (by rw [he]; exact le_max_right _ _) hi hi' h1 h2 s

theorem normalized_factors
    (θ : FiniteAddChar (ResidueField F)) (θ' : FiniteAddChar (ResidueField L))
    (ht : θ ≠ 1) (ht' : θ' ≠ 1) (a : NormalizedAuto C.leftUnit m) :
    C.AutoFactors a.val (C.normalizedInductionEquiv m hlim hm θ θ' ht ht' hp a).val := by
  obtain ⟨A,hi,hi',he,he',_,_⟩ := C.realize_normalized m hlim hm θ θ' ht ht' hp a
  have hs := a.property.1
  have hs' := (C.normalizedInductionEquiv m hlim hm θ θ' ht ht' hp a).property.1
  rw [he] at hs
  rw [he'] at hs'
  rw [he,he']
  exact C.compactAuto_factors m hlim hm hp A hi hi' hs hs'

include hlim hm hp in
theorem normalized_transport :
    ∃ e : NormalizedAuto C.leftUnit m ≃ NormalizedAuto C.rightUnit m,
      ∀ a, C.AutoFactors a.val (e a).val := by
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  obtain ⟨φ,hφ⟩ := exists_conductor_neg_one L
  exact ⟨C.normalizedInductionEquiv m hlim hm _ _ (basePsi_ne_one F ψ hψ)
    (basePsi_ne_one L φ hφ) hp, C.normalized_factors m hlim hm hp _ _
      (basePsi_ne_one F ψ hψ) (basePsi_ne_one L φ hφ)⟩

include hlim hp in
theorem finite_automorphic_transport (a : AutoClass F) (ha : a.swan = m) :
    ∃ b : AutoClass L, b.swan = m ∧ C.AutoFactors a b := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (by simp [h])
  obtain ⟨e,he⟩ := C.normalized_transport m hlim hm hp
  obtain ⟨x,μ,η,_,_,_,_,hs,hf⟩ := C.unnormalize (by omega) m hp e he a ha
  exact ⟨_,hs,hf⟩

end
end GL3LLC.CloseFields.Proximity
