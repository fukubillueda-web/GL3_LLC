import GL3LLC.FieldSquareAdapted
import GL3LLC.FieldSquareGaussian
import GL3LLC.WeilCoordinates
import GL3LLC.AutomorphicCubicFactors

/-!
# Transport of the two automorphic local factor formulas

Compare the representations over their original fields. The
coefficient and β+c are transported together. In the low range
an arbitrary change of uniformizer multiplies the even Gaussian
coefficient by a square. In the high range one uses the degree-one
induction law for the rank-one factor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.FieldSquare

open LocalWeil MonomialInduction GodementJacquet RankThree AutomorphicCubic
open CompactInducedLine Section17Supercuspidal IwahoriDeterminantPhase

noncomputable section

variable {K F D E : Type} [Field K] [Field F] [Field D] [Field E]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K D] [ValuativeExtension K D] [Module.Finite K D]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (a : LocalIdentification K F) (b : LocalIdentification D E)
  (h : ∀ x, b.e (algebraMap K D x) = algebraMap F E (a.e x))

variable (d : Module.finrank K D = 3) (r : residueDegree K D = 1)
  (d' : Module.finrank F E = 3) (r' : residueDegree F E = 1)
  (p : ringOfIntegers D) (hp : (ValuativeRel.valuation D).IsUniformizer (p : D))
  (p' : ringOfIntegers E) (hp' : (ValuativeRel.valuation E).IsUniformizer (p' : E))
  (ψ : LocalAddCharData K) (hψ : ψ.conductor = -1) (hK : residueCharacteristic K = 3)
  (hF : residueCharacteristic F = 3)
  (m : ℕ) (hm : 0 < m) (hm' : ¬ 3 ∣ m) (β : D) (hβ : ord D β = ↑(-(m : ℤ)))
  (ξ : ContinuousQuasiChar E)
  (I : Subgroup (Group3 K)) (χ : I →* ℂˣ)
  (hd : Adapted K D d r p hp ψ m β (b.pull ξ) I χ)
  (J : Subgroup (Group3 F)) (η : J →* ℂˣ)
  (he : Adapted F E d' r' p' hp' (a.psi ψ) m (b.e β) ξ J η)

open CubicInductionConstant

variable (B : Auto K) (hB : IsInduced I χ B.rep) (A : Auto F) (hA : IsInduced J η A.rep)

include h hψ hK hF hm hm' hβ hd he hB hA

theorem matrix_epsilon (ν : LocalQuasiCharData F) (s : ℂ) :
    GodementJacquet.epsilon K (GodementJacquet.twist K B.rep (a.pull ν.character)) ψ s =
    GodementJacquet.epsilon F (GodementJacquet.twist F A.rep ν.character) (a.psi ψ) s := by
  have hψ' := a.conductor hK ψ hψ
  have hβ' := (b.order β).trans hβ
  obtain ⟨_,c,hc,x,hx,_,hl,hh⟩ := all_automorphic_twists K D d r p hp ψ hψ m hm β hβ
    (b.pull ξ) I χ hd B.rep hB (a.pullData ν) hK hm'
  obtain ⟨_,hl',hh'⟩ := automorphic_factors F E d' r' p' hp' (a.psi ψ) hψ'
    m hm (b.e β) hβ' ξ J η he A.rep hA A.superc ν (a.e c) (a.coefficient ψ ν c hc)
    (b.units x) (twist_point a b h _ _ _ hx) hF hm'
  have hne : m ≠ 3 * (ν.conductor - 1) := fun h => hm' ⟨_,h⟩
  change GodementJacquet.epsilon K (GodementJacquet.twist K B.rep
    (a.pullData ν).character) ψ s = _
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨u,hu,hΓ⟩ := hh hlt
    obtain ⟨u',hu',hΓ'⟩ := hh' hlt
    have heq : u' = a.units u := Units.ext (by rw [hu',LocalIdentification.units_coe,hu])
    obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma K (a.pullData ν) ψ) := AdmissibleGamma.exists_admissible
    obtain ⟨Γ'⟩ : Nonempty (AdmissibleGamma F ν (a.psi ψ)) := AdmissibleGamma.exists_admissible
    rw [hΓ Γ s,hΓ' Γ' s,heq,a.line ψ ν Γ Γ',← norm_units a b h,
      ← map_pow,← map_div,← trace_map a.e b.e h,a.psi_map]
    rfl
  rw [hl hlt s,hl' hlt s,← norm_units a b h,← trace_map a.e b.e h,
    ← map_ofNat a.e 3,← map_mul,← map_add,a.psi_map,a.power]
  by_cases hm₀ : Even m
  · rw [if_pos hm₀,if_pos hm₀,gaussian a b h d r d' r' p hp p' hp' ψ hψ hψ' m hm₀ β hβ]
    rfl
  rw [if_neg hm₀,if_neg hm₀]
  rfl

/-- Transport the Laurent comparison, making no separability
assumption on either cubic extension. -/
theorem comparison (R : Weil K) (hω : R.det = Fourier.pullLine K D (b.pull ξ))
    (hM : Match ψ B.cls R.cls) :
    (a.weil R).det = Fourier.pullLine F E ξ ∧ Match (a.psi ψ) A.cls (a.weil R).cls := by
  have hdet := a.det R _ (hω.trans (scalar a b h ξ).symm)
  obtain ⟨_,_,_,hfac⟩ := (match_cls hψ B R).mp hM
  refine ⟨hdet,?_,?_⟩
  · rw [Weil.det_cls, hdet]
    exact scalar_action a b d' r' p' hp' ψ m β ξ J η he A hA
  intro ν s
  rw [← Auto.cls_twist, Auto.eps_cls _ _ (a.conductor hK ψ hψ)]
  exact (a.epsilon R ψ ν s).trans ((hfac _ s).trans
    (matrix_epsilon a b h d r d' r' p hp p' hp' ψ hψ hK hF m hm hm' β hβ ξ I χ hd J η he
      B hB A hA (canonicalLocalQuasiCharData F ν) s))

end
end GL3LLC.FieldSquare
