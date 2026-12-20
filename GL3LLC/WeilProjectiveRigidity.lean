import GL3LLC.ClassicalLocalConverse
import GL3LLC.CyclicWeilQuotient
import GL3LLC.WeilDeterminantExtension

/-!
# Removing the character ambiguity in Galois invariance

In `lem:linear-Galois-invariance`, the determinant forces the projective
character to be cubic. The equality of all twisted epsilon factors makes
this character an automorphic self-twist by local converse. Equality of
the two self-twist groups then removes the ambiguity on the Weil side.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open CategoryTheory MonomialInduction CubicInductionConstant FiniteGaloisRepresentations

/-- Twisting preserves a chosen isomorphism between two models. -/
noncomputable def MonomialInduction.twistCongr {G : Type} [Group G]
    {V V' : FDRep ℂ G} (i : V ≅ V') (ν : G →* ℂˣ) : twist V ν ≅ twist V' ν := by
  let L := FDRep.isoToLinearEquiv i
  refine Action.mkIso L.toFGModuleCatIso (fun g => ?_)
  ext : 1
  change L.toLinearMap.comp ((ν g : ℂ) • V.ρ g) =
    ((ν g : ℂ) • V'.ρ g).comp L.toLinearMap
  ext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, FDRep.Iso.conj_ρ i,
    LinearEquiv.conj_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, L]

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LocalWeil

/-- On the intersection of the two open kernels the scalar character
acts trivially. The common determinant bounds its order. -/
theorem projective_lift (τ U : FDRep ℂ (W F)) (hs : smooth F τ)
    (hd : Module.finrank ℂ τ = 3) (hu : smooth F U)
    (hdet : determinantCharacter U = determinantCharacter τ)
    (α : W F →* ℂˣ) (i : U ≅ twist τ α) :
    ∃ η : ContinuousQuasiChar F, lift F η = α ∧ η ^ 3 = 1 := by
  classical
  have hα : smoothChar F α := by
    have hpos : 0 < Module.finrank ℂ τ := by omega
    letI : Nontrivial τ := Module.finrank_pos_iff.mp hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : τ)
    obtain ⟨S, hS⟩ := hs
    obtain ⟨T, hT⟩ := hu
    refine ⟨S ∪ T, fun g hg => ?_⟩
    have hτ := hS g (small_mono F Finset.subset_union_left hg)
    have hU := hT g (small_mono F Finset.subset_union_right hg)
    have he : (twist τ α).ρ g = 1 := by
      rw [FDRep.Iso.conj_ρ i, hU]
      ext w
      exact (FDRep.isoToLinearEquiv i).apply_symm_apply w
    apply Units.ext
    apply smul_left_injective ℂ hv
    change (α g : ℂ) • v = (1 : ℂ) • v
    rw [one_smul]
    have he' : (twist τ α).ρ g v = v := by rw [he]; rfl
    rwa [twist_apply, hτ, Module.End.one_apply] at he'
  have he : determinantCharacter (twist τ α) = determinantCharacter U := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    change LinearMap.det ((twist τ α).ρ g) = LinearMap.det (U.ρ g)
    rw [FDRep.Iso.conj_ρ i]
    exact LinearMap.det_conj _ (FDRep.isoToLinearEquiv i)
  rw [determinantCharacter_twist, hd, hdet] at he
  obtain ⟨η, rfl⟩ := ((reciprocity F).2 α).mp hα
  refine ⟨η, rfl, lift_injective F ?_⟩
  change liftHom F (η ^ 3) = liftHom F 1
  rw [map_pow, map_one]
  exact (mul_eq_left (a := determinantCharacter τ)).mp he

/-- Isomorphisms of the conjugate representations give the intertwining
operators required for descent along the actual inclusion of Weil groups. -/
theorem invariant_of_conjugation (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
    [Module.Finite F T] [IsGalois F T] (τ : FDRep ℂ (W T))
    (h : ∀ t : W F, Nonempty (resRep (conjugation F T t).toMonoidHom τ ≅ τ)) :
    DeterminantDescent.Invariant (inclusion F T) τ := by
  intro t
  obtain ⟨i⟩ := h t
  let e := FDRep.isoToLinearEquiv i.symm
  refine ⟨⟨e.toLinearMap, e.symm.toLinearMap, by ext v; exact e.apply_symm_apply v,
    by ext v; exact e.symm_apply_apply v⟩, ?_⟩
  intro x y hxy
  have hy : conjugation F T t x = y := by
    apply inclusion_injective F T
    rw [inclusion_conjugation, hxy, mul_inv_cancel_right]
  subst y
  change e.toLinearMap.comp (τ.ρ x) =
    ((resRep (conjugation F T t).toMonoidHom τ).ρ x).comp e.toLinearMap
  rw [FDRep.Iso.conj_ρ i.symm]
  ext v
  exact (congrArg (fun z => e (τ.ρ x z)) (e.symm_apply_apply v)).symm

end LocalWeil

namespace CubicComparison

open LocalWeil

/-- A projectively equivalent smooth representation with the same determinant
and all the same twisted epsilon factors is isomorphic to the matched one. -/
theorem projective_rigidity {E : Type} [Field E] [TopologicalSpace E] [Algebra F E]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (m : ℕ)
    (ξ : ContinuousQuasiChar E) (π : Representation ℂ (GodementJacquet.Group3 F) V)
    (τ : FDRep ℂ (W F)) (hM : Matches F E ψ m ξ π τ)
    (hx : selfTwists F τ = AutomorphicSelfTwist.X F π)
    (U : FDRep ℂ (W F)) (hu : smooth F U)
    (hdet : determinantCharacter U = determinantCharacter τ)
    (he : ∀ (ν : ContinuousQuasiChar F) (s : ℂ),
      epsilon F (twist U (lift F ν)) ψ s = epsilon F (twist τ (lift F ν)) ψ s)
    (hproj : ∃ α : W F →* ℂˣ, Nonempty (U ≅ twist τ α)) :
    Nonempty (U ≅ τ) := by
  obtain ⟨α, ⟨i⟩⟩ := hproj
  obtain ⟨η, rfl, hc⟩ := projective_lift F τ U hM.2.1 hM.1 hu hdet α i
  have hη : η ∈ selfTwists F τ := by
    rw [hx]
    apply GodementJacquet.converse_twist F π hM.2.2.2.2.2.2.1 ψ hψ
      (ξ.toMonoidHom.comp (Units.map (algebraMap F E).toMonoidHom))
      hM.2.2.2.2.2.2.2.2.2.1 η hc
    intro ν s
    rw [← epsilon_all F ψ m ξ π τ hM, ← epsilon_all F ψ m ξ π τ hM,
      ← he ν s, lift_mul, ← twist_twist]
    exact epsilon_iso F _ _ (smooth_twist F _ ν (smooth_twist F τ η hM.2.1))
      (smooth_twist F U ν hu) (twistCongr i.symm (lift F ν)) ψ s
  obtain ⟨j⟩ := (mem_selfTwists F τ η).mp hη
  exact ⟨i ≪≫ j.symm⟩

end CubicComparison
end GL3LLC
