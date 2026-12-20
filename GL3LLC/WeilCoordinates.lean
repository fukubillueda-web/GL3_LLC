import GL3LLC.LocalIdentification
import GL3LLC.WeilDegreeOne
import GL3LLC.RankThreeMatching

/-!
# Weil parameters in new local coordinates

Use degree-one restriction along the field isomorphism. The transport
of every twist and both epsilon expressions is a consequence of the
ordinary induction laws. No matching bijection is used here.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

noncomputable section

variable {K F : Type} [Field K] [Field F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace LocalIdentification

open LocalWeil RankThree MonomialInduction CubicInductionConstant

variable (a : LocalIdentification K F)

theorem pull_norm (χ : ContinuousQuasiChar F) (x : Fˣ) :
    letI := a.algebra
    letI := a.finite
    a.pull χ (normUnits K F x) = χ x := by
  obtain ⟨y,rfl⟩ := a.units.surjective x
  letI := a.algebra
  letI := a.finite
  rw [a.norm]
  rfl

def weil (R : Weil K) : Weil F := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  exact ⟨restrict K F R.rep,R.dim,smooth_restrict K F R.rep R.sm,
    irreducible_restrict_one K F a.degree R.rep R.irr⟩

theorem det (R : Weil K) (χ : ContinuousQuasiChar F) (hd : R.det = a.pull χ) :
    (a.weil R).det = χ := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  apply lift_injective F
  rw [← (a.weil R).det_spec]
  apply MonoidHom.ext
  intro g
  change determinantCharacter (restrict K F R.rep) g = χ (recMap F g)
  rw [determinant_restrict,R.det_spec,hd]
  change a.pull χ (recMap K (inclusion K F g)) = _
  rw [recMap_inclusion]
  exact a.pull_norm χ _

theorem epsilon (R : Weil K) (ψ : LocalAddCharData K) (ν : ContinuousQuasiChar F) (s : ℂ) :
    LocalWeil.epsilon F (twist (a.weil R).rep (lift F ν)) (a.psi ψ) s =
      LocalWeil.epsilon K (twist R.rep (lift K (a.pull ν))) ψ s := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  have hl : lift F ν = (lift K (a.pull ν)).comp (inclusion K F) := by
    apply MonoidHom.ext
    intro g
    change ν (recMap F g) = a.pull ν (recMap K (inclusion K F g))
    rw [recMap_inclusion]
    exact (a.pull_norm ν _).symm
  rw [hl]
  exact epsilon_restrict_one K F a.degree ψ _
    (smooth_twist K R.rep (a.pull ν) R.sm) s

theorem line (ψ : LocalAddCharData K) (ν : LocalQuasiCharData F)
    (Γ : AdmissibleGamma K (a.pullData ν) ψ) (Γ' : AdmissibleGamma F ν (a.psi ψ)) (s : ℂ) :
    lineEpsilon F ν (a.psi ψ) Γ' s = lineEpsilon K (a.pullData ν) ψ Γ s := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  exact lineEpsilon_one_extension K F a.degree ψ _ ν
    (fun x => (a.pull_norm ν.character x).symm) Γ Γ' s

include a in
theorem power (m : ℤ) (s : ℂ) : EpsilonPower.power F m s = EpsilonPower.power K m s := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  exact EpsilonPower.power_eq_of_residueDegree_one K F a.residue _ _

end LocalIdentification

end
end GL3LLC
