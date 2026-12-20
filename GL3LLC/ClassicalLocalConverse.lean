import GL3LLC.WeilSelfTwistSubgroup
import GL3LLC.AutomorphicTwistSubgroup
import GL3LLC.CubicComparison

/-!
# Local converse and self-twists of matched representations

Henniart, La conjecture de Langlands locale pour GL(3), Mémoires SMF
11–12 (1983), §3.2, Lemma 3.2.1, p. 29 and Proposition 3.2, pp. 29–30.
https://www.numdam.org/item/10.24033/msmf.295.pdf

We use the case with common central character. In rank three, the
standard L-factor of a supercuspidal is one, also after twisting.
See Goldfeld–Jacquet, Automorphic representations and L-functions for
GL(n), §2.3 p. 8, https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf.
The additive character has FML conductor −1, as required by the
Godement–Jacquet normalization in this project.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open GodementJacquet Section17Supercuspidal Section17ActualSelfTwists
open LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

namespace GodementJacquet

/-- Henniart §3.2, Lemma 3.2.1 for supercuspidals. The scalar actions
on the two spaces are specified at every element of Fˣ. -/
axiom local_converse (π : Representation ℂ (Group3 F) V)
    (π' : Representation ℂ (Group3 F) V') (hπ : IsSupercuspidal π)
    (hπ' : IsSupercuspidal π') (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ω : Fˣ →* ℂˣ)
    (hω : ∀ (t : Fˣ) (v : V), π (Units.map (algebraMap F (Mat F)).toMonoidHom t) v =
      (ω t : ℂ) • v)
    (hω' : ∀ (t : Fˣ) (v : V'), π' (Units.map (algebraMap F (Mat F)).toMonoidHom t) v =
      (ω t : ℂ) • v)
    (he : ∀ (ν : ContinuousQuasiChar F) (s : ℂ),
      epsilon F (twist F π ν) ψ s = epsilon F (twist F π' ν) ψ s) :
    Nonempty (Representation.Equiv π π')

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem twist_twist (π : Representation ℂ (Group3 F) V) (η ν : ContinuousQuasiChar F) :
    twist F (twist F π η) ν = twist F π (η * ν) := by
  rw [twist, twist, twist, inverseDeterminantTwist_mul, mul_inv η ν]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem twist_cube_center (π : Representation ℂ (Group3 F) V)
    (η : ContinuousQuasiChar F) (hη : η ^ 3 = 1) (t : Fˣ) (v : V) :
    twist F π η (Units.map (algebraMap F (Mat F)).toMonoidHom t) v =
      π (Units.map (algebraMap F (Mat F)).toMonoidHom t) v := by
  have hd : Matrix.GeneralLinearGroup.det
      (Units.map (algebraMap F (Mat F)).toMonoidHom t) = t ^ 3 := by
    apply Units.ext
    change Matrix.det (algebraMap F (Mat F) (t:F)) = ↑(t ^ 3)
    simp [Algebra.algebraMap_eq_smul_one]
  have ht : η t ^ 3 = 1 := by
    simpa [pow_succ] using DFunLike.congr_fun hη t
  rw [twist_apply, hd, map_pow, ht, Units.val_one, one_smul]

theorem converse_twist (π : Representation ℂ (Group3 F) V) (hπ : IsSupercuspidal π)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ω : Fˣ →* ℂˣ)
    (hω : ∀ (t : Fˣ) (v : V), π (Units.map (algebraMap F (Mat F)).toMonoidHom t) v =
      (ω t : ℂ) • v)
    (η : ContinuousQuasiChar F) (hη : η ^ 3 = 1)
    (he : ∀ (ν : ContinuousQuasiChar F) (s : ℂ),
      epsilon F (twist F π (η * ν)) ψ s = epsilon F (twist F π ν) ψ s) :
    η ∈ AutomorphicSelfTwist.X F π := by
  apply local_converse F π (twist F π η) hπ
    (supercuspidal_twist F π hπ (canonicalLocalQuasiCharData F η)) ψ hψ ω hω
  · exact fun t v => (twist_cube_center F π η hη t v).trans (hω t v)
  · intro ν s
    rw [twist_twist, he]

end GodementJacquet

namespace CubicComparison

variable {E : Type} [Field E] [TopologicalSpace E] [Algebra F E]
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (m : ℕ)
  (ξ : ContinuousQuasiChar E) (π : Representation ℂ (Group3 F) V)
  (τ : FDRep ℂ (W F)) (hM : Matches F E ψ m ξ π τ)

include hM in
theorem epsilon_all (ν : ContinuousQuasiChar F) (s : ℂ) :
    LocalWeil.epsilon F (MonomialInduction.twist τ (lift F ν)) ψ s =
    GodementJacquet.epsilon F (twist F π ν) ψ s :=
  (hM.2.2.2.2.2.2.2.2.2.2 (canonicalLocalQuasiCharData F ν)).2.2.2.2.2.2 s

include hψ hM in
theorem selfTwists_le : selfTwists F τ ≤ AutomorphicSelfTwist.X F π := by
  intro η hη
  apply converse_twist F π hM.2.2.2.2.2.2.1 ψ hψ
    (ξ.toMonoidHom.comp (Units.map (algebraMap F E).toMonoidHom))
    hM.2.2.2.2.2.2.2.2.2.1 η (selfTwist_cube F τ hM.1 η hη)
  intro ν s
  rw [← epsilon_all F ψ m ξ π τ hM, ← epsilon_all F ψ m ξ π τ hM]
  exact epsilon_selfTwist F τ hM.2.1 η hη ν ψ s

include hψ hM in
theorem selfTwists_eq (hn : Nat.card (SelfTwist.X τ) = 9)
    (hf : Finite (AutomorphicSelfTwist.X F π))
    (hb : Nat.card (AutomorphicSelfTwist.X F π) ≤ 9) :
    selfTwists F τ = AutomorphicSelfTwist.X F π ∧
      Nat.card (AutomorphicSelfTwist.X F π) = 9 := by
  have hc := card_selfTwists F τ hM.2.1 hM.1
  rw [hn] at hc
  have hl := selfTwists_le F ψ hψ m ξ π τ hM
  have he : selfTwists F τ = AutomorphicSelfTwist.X F π :=
    Subgroup.eq_of_le_of_card_ge hl (hc.symm ▸ hb)
  exact ⟨he, he ▸ hc⟩

end CubicComparison
end GL3LLC
