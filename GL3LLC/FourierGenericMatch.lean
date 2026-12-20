import GL3LLC.FourierGeneric
import GL3LLC.FourierConstantFamily
import GL3LLC.FourierDegreeOne
import GL3LLC.RankThreeMatching
import GL3LLC.CubicComparison

/-!
# Matching on the principal open of the cubic deformation

At any point where the coefficient of the different is nonzero, the
quadratic unit rule is precisely the one required by the deep theorem
with w = 1. The generic induction identifies the Weil representation
there with the Fourier parameter, including its unramified factor.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open LocalWeil CategoryTheory WittPolar RankThree GodementJacquet
open LaurentEmbedding LaurentEmbedding.Extension CompactInducedLine
open Section17Supercuspidal CubicInductionConstant

noncomputable section

section Comparison

variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]

theorem match_of_induction (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (m : ℕ)
    (ξ : ContinuousQuasiChar E) (A : Auto F) (R : Weil F) (V : FDRep ℂ (W F))
    (hi : Nonempty (R.rep ≅ V)) (h : CubicComparison.Matches F E ψ m ξ A.rep V) :
    R.det = pullLine F E ξ ∧ Match ψ A.cls R.cls := by
  have he := CubicComparison.epsilon_all F ψ m ξ A.rep V h
  obtain ⟨hd,hs,hir,_,_,_,_,_,hdet,hω,_⟩ := h
  let D : Weil F := ⟨V,hd,hs,hir⟩
  have hc : R.cls = D.cls := (R.cls_eq_iff D).mpr hi
  have hf : D.det = pullLine F E ξ :=
    lift_injective F (D.det_spec.symm.trans (MonoidHom.ext hdet))
  rw [← R.det_cls,hc,D.det_cls]
  exact ⟨hf,(match_cls hψ A D).mpr ⟨pullLine F E ξ,hdet,hω,he⟩⟩

theorem central_of_match (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (A : Auto F) (R : Weil F) (h : Match ψ A.cls R.cls) (ν : ContinuousQuasiChar F) :
    LocalWeil.central F (MonomialInduction.twist R.rep (lift F ν)) ψ =
      GodementJacquet.central F (GodementJacquet.twist F A.rep ν) ψ := by
  obtain ⟨_,_,_,he⟩ := (match_cls hψ A R).mp h
  have h' := he ν (1/2)
  rw [LocalWeil.epsilon_half, GodementJacquet.epsilon, EpsilonPower.power_half, mul_one] at h'
  exact Units.ext h'

end Comparison

variable {K : Type} [Field K] [Finite K] [CharP K 3]

/-- Restriction of a character in the chosen Laurent coordinates. -/
def scalarLine (T : K⸨X⸩) (hT : 0 < T.order) (ξ : ContinuousQuasiChar K⸨X⸩) :
    ContinuousQuasiChar K⸨X⸩ :=
  let x : ContinuousQuasiChar (Extension T hT) := ξ
  pullLine K⸨X⸩ (Extension T hT) x

def model (I : Subgroup (Group3 K⸨X⸩)) (χ : I →* ℂˣ)
    (h : IsSupercuspidal (rep I χ)) : Auto K⸨X⸩ :=
  ⟨_, rep I χ, h⟩

variable {k : Type} [Field k] [CharP k 3] {n : ℕ}

set_option maxHeartbeats 1600000 in
/-- At every point of the principal open the determinant and every
twisted epsilon factor agree for any adapted realization. -/
theorem generic_match (a : WittPolar.Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (hn : 0 < n) (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l)
    (f : k[X] →+* K) (τ : ContinuousQuasiChar K⸨X⸩)
    (hτ : QuasiCharTrivialOnUnitFiltration _ τ 1) (hf : f (deformedL a m e l) ≠ 0) :
    let T := WittLift.map f (deformedT a m e l c)
    let B := WittLift.map f (deformedBeta a m e l)
    let Γ := deformedGamma a e l f τ
    let ξ := deformedXi a m e l ha hm hpos hp f τ
    let c' := Units.map (f.comp Polynomial.C).toMonoidHom c
    ∃ (hT : 0 < T.order) (h3 : T.order = 3) (hΓ : sw Γ = m),
      let R := parameter m hp c' Γ hΓ
      R.det = scalarLine T hT ξ ∧
      ∀ (I : Subgroup (Group3 K⸨X⸩)) (χ : I →* ℂˣ), CubicAdapted T hT h3 m B ξ I χ →
        ∃ hs : IsSupercuspidal (rep I χ), Match (laurentPsi K) (model I χ hs).cls R.cls := by
  intro T B Γ ξ c'
  obtain ⟨hT,h3,hd,_,hr,hB,_,_,hΓ,_,⟨I,χ,ht,_⟩,hopen⟩ :=
    deformed_type a m e l c ha hm hpos hp he hml hl f τ hτ
  obtain ⟨hs,hdiff,_,hquad⟩ := hopen hf
  letI := hs
  obtain ⟨_,_,_,hiso⟩ := deformed_induction a m e l c ha hm hpos hp hn he hml hl f τ hτ hf
  let R := parameter m hp c' Γ hΓ
  let E := Extension T hT
  let x : ContinuousQuasiChar E := ξ
  have hq : ∀ u : Eˣ, u ∈ unitFiltration E ((m+1-1)/2) →
      x u = (ArtinTraceCharacter.traceAddCharData K⸨X⸩ E (laurentPsi K)).character
        (identify T hT B * ((u : E) - 1 - ((u : E) - 1)^2 / 2)) := by
    intro u hu
    have hlat : (u : E) - 1 ∈ lattice E (↑(m/2 : ℕ)) := by
      rw [Nat.add_sub_cancel] at hu
      rw [show m / 2 = m / 2 - 1 + 1 by omega] at hu ⊢
      exact (mem_unitFiltration_succ_iff_sub_mem_lattice E _ u).mp hu
    exact hquad _ hlat u (by abel)
  have hder : ord E (Polynomial.aeval (uniformizer T hT : E)
      (Polynomial.derivative (minpoly K⸨X⸩ (uniformizer T hT : E)))) =
        (((↑(1 : ℕ) : ℤ) + 2) : WithTop ℤ) := by
    norm_num
    exact hdiff
  have hall : ∀ (J : Subgroup (Group3 K⸨X⸩)) (θ : J →* ℂˣ), CubicAdapted T hT h3 m B ξ J θ →
      ∃ h : IsSupercuspidal (rep J θ),
        R.det = scalarLine T hT ξ ∧ Match (laurentPsi K) (model J θ h).cls R.cls := by
    intro J θ ht'
    have hi : IsInduced J θ (rep J θ) := ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩
    have h := (CubicComparison.deep K⸨X⸩ E hd hr (uniformizer T hT)
      (uniformizer_isUniformizer T hT) (laurentPsi K) (laurentPsi_conductor K) m
      (identify T hT B) hB x J θ ht' _ hi (ringChar.eq _ 3) hp 1 hpos hder hq).2
    have ht'' := h.2.2.2.2.2.2.1
    exact ⟨ht'',match_of_induction _ (laurentPsi_conductor K) m x (model J θ ht'') R _ hiso h⟩
  obtain ⟨_,hdet,_⟩ := hall I χ ht
  refine ⟨hT,h3,hΓ,hdet,?_⟩
  intro J θ ht'
  obtain ⟨h,_,hm'⟩ := hall J θ ht'
  exact ⟨h,hm'⟩

end
end GL3LLC.Fourier
