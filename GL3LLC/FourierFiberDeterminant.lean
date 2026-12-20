import GL3LLC.WeilUpperBreak
import GL3LLC.FourierBridge
import GL3LLC.FourierGaussFamily
import GL3LLC.FourierDetBound
import GL3LLC.FourierSymbol

/-!
# The quotient of the two determinant values

For the second transform from zero the dimension exceeds the Swan
conductor. Its determinant is therefore tame. Evaluating this line
at the target parameter and dividing by the source determinant at
the source parameter gives the signed central local constant.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction WittPolar RankThree CubicInductionConstant CubicResidueData

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

section Determinant

variable (V : FDRep ℂ (W k⸨X⸩)) (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V)

private theorem zero_simple :
    let U := transform k standardPsi0 .zero V hs hi
    smooth k⸨X⸩ U ∧ Irreducible k⸨X⸩ U ∧
    Module.finrank ℂ U = Module.finrank ℂ V + swan k⸨X⸩ V ∧
    swan k⸨X⸩ U = swan k⸨X⸩ V :=
  transform_simple k standardPsi0 standard_ne_one .zero V hs hi (by simp [Source.allowed])

def zeroDet : ContinuousQuasiChar k⸨X⸩ :=
  (determinant_lift k⸨X⸩ _ (zero_simple V hs hi).1).choose

theorem zeroDet_spec :
    determinantCharacter (transform k standardPsi0 .zero V hs hi) =
      lift k⸨X⸩ (zeroDet V hs hi) :=
  (determinant_lift k⸨X⸩ _ (zero_simple V hs hi).1).choose_spec

/-- The determinant of any irreducible local transform from zero
is tame, including the case of a tame input. -/
theorem zeroDet_tame :
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ (zeroDet V hs hi) 1 := by
  obtain ⟨hs',hi',hd,hw⟩ := zero_simple V hs hi
  have h := determinant_swan_le k⸨X⸩ _ hs' hi'
    (canonicalLocalQuasiCharData _ (zeroDet V hs hi)) (zeroDet_spec V hs hi)
  rw [hd,hw] at h
  apply (sw_le_iff_trivial _ 0).mp
  by_contra! hpos
  have hh := Nat.le_mul_of_pos_right (Module.finrank ℂ V + swan k⸨X⸩ V) hpos
  have hle := hh.trans h
  have := hi.2
  omega

theorem zeroDet_value :
    (zeroDet V hs hi (parameterUnit k) : ℂ) = fourierD k standardPsi0 V hs hi := by
  rw [fourierD,zeroDet_spec]
  exact congrArg (fun t => (zeroDet V hs hi t : ℂ)) (atParameter_rec k).symm

end Determinant

variable (R : Weil k⸨X⸩) (ν : ContinuousQuasiChar k⸨X⸩)

/-- Line on the punctured target of the second Fourier transform. -/
def secondLine : ContinuousQuasiChar k⸨X⸩ :=
  zeroDet (R.twist ν).rep (R.twist ν).sm (R.twist ν).irr

theorem secondLine_tame :
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ (secondLine R ν) 1 :=
  zeroDet_tame _ _ _

def determinantValue : ℂˣ :=
  secondLine R ν (parameterUnit k) / (R.det * ν^3) (parameterUnit k)

theorem determinantValue_eq :
    (determinantValue R ν : ℂ) =
      weightFactor k (swan k⸨X⸩ (R.twist ν).rep) *
        (central k⸨X⸩ (R.twist ν).rep (laurentPsi k) : ℂ) := by
  let U := R.twist ν
  have h := determinant_epsilon_three k U.rep U.sm U.irr U.dim
  have he : determinantCharacter U.rep (atParameter k) = (R.det * ν^3) (parameterUnit k) := by
    rw [U.det_spec]
    change U.det (recMap k⸨X⸩ (atParameter k)) = _
    rw [atParameter_rec]
    exact DFunLike.congr_fun (WeilClass.det_twist R.cls ν) _
  dsimp only at h
  rw [he] at h
  rw [determinantValue, Units.val_div_eq_div_val, secondLine, zeroDet_value,
    div_eq_iff (Units.ne_zero _), h, weightFactor, mul_right_comm]

omit [CharP k 3] in
theorem determinant_twist_bound
    (m : ℕ) (h : swan k⸨X⸩ (R.twist ν).rep = m) :
    3 * sw (R.det * ν^3) ≤ m := by
  have hh := determinant_swan_le k⸨X⸩ (R.twist ν).rep (R.twist ν).sm (R.twist ν).irr
    (canonicalLocalQuasiCharData _ (R.twist ν).det) (R.twist ν).det_spec
  have he : (R.twist ν).det = R.det * ν^3 := WeilClass.det_twist R.cls ν
  rw [he, h, (R.twist ν).dim] at hh
  exact hh

theorem determinantValue_parameter (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ)
    (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = m) :
    let U := parameter m hp c Γ hΓ
    let S := max m (3 * sw ν)
    3 * sw U.det < m ∧ 3 * sw (U.det * ν^3) ≤ S ∧
    QuasiCharTrivialOnUnitFiltration _ (secondLine U ν) 1 ∧
    (determinantValue U ν : ℂ) = weightFactor k S *
      (central k⸨X⸩ (U.twist ν).rep (laurentPsi k) : ℂ) := by
  intro U S
  have hw : swan k⸨X⸩ (U.twist ν).rep = S := sigma_twist_swan m hp c Γ hΓ ν
  exact ⟨sigma_det_lt m hp c Γ hΓ _ U.det_spec,determinant_twist_bound U ν S hw,
    secondLine_tame U ν, (determinantValue_eq U ν).trans (by rw [hw])⟩

end
end GL3LLC.Fourier
