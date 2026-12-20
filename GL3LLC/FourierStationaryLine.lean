import GL3LLC.FourierFiniteLine
import GL3LLC.FourierKummer
import GL3LLC.LaurentDiscriminant

/-!
# The line in the stationary phase formula

The Artin–Schreier factors cancel and the two Kummer lines combine
to the norm pullback of the cubic discriminant character. Gaussian
normalization and removal of any unramified twist are performed
on the actual induced representations.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil MonomialInduction CategoryTheory WittPolar
open LaurentEmbedding LaurentEmbedding.Extension
open ClassicalQuadraticNormCharacter CubicInductionConstant

noncomputable section
variable {k : Type} [Field k] [Finite k] [CharP k 3]

local notation "δ" => LaurentSeries.derivative (V := k) k

def stationaryLine (b d : k⸨X⸩) (h : -1/2 * (δ d / δ b) ≠ 0)
    (χ : ContinuousQuasiChar k⸨X⸩) :=
  χ * asChar k (b*d) *
    quadraticNormCharacter k⸨X⸩ (Extension.odd_residue k) (Units.mk0 (-1/2 * (δ d / δ b)) h)

variable (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3) (hd : (LaurentSeries.derivative k T).order = 3)
  (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (B : k⸨X⸩) (hB : B ≠ 0)
  (hprod : B*T = criticalB m c)
  (hdc : -1/2 * (LaurentSeries.derivative k (T⁻¹) / LaurentSeries.derivative k (criticalB m c)) ≠ 0)
  (ξ ν : ContinuousQuasiChar k⸨X⸩)

local notation "E" => Extension T hT

def discLift [Algebra.IsSeparable k⸨X⸩ (Extension T hT)] : ContinuousQuasiChar k⸨X⸩ :=
  (discriminantDet k⸨X⸩ (Extension T hT)).compNorm (S := E)

include h3 hprod in
theorem stationaryLine_eq :
    letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd)
    stationaryLine (criticalB m c) T⁻¹ hdc (gamma m hp B hB ξ * ν) =
      (ξ * discLift T hT) * ν := by
  letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd)
  have ht : ord k⸨X⸩ T = 3 := by
    rw [ord_laurent (parameter_ne_zero T hT),h3]
    rfl
  have he : criticalB m c * T⁻¹ = B := by
    rw [← hprod,mul_assoc,mul_inv_cancel₀ (parameter_ne_zero T hT),mul_one]
  have hk := legendre_kummer m c T B hp ht hprod (Extension.odd_residue k)
    hB hdc (fourierRadicand T hT hd).ne_zero
  have hm : discLift T hT = quadraticNormCharacter _ (Extension.odd_residue k)
      (fourierRadicand T hT hd) := discriminantDet_compNorm T hT h3 hd
  erw [hm, ← hk, stationaryLine,he,gamma,asChar_neg]
  apply ContinuousMonoidHom.ext
  intro x
  simp only [ContinuousMonoidHom.mul_apply]
  change ξ x * (asChar k B x)⁻¹ * _ * _ * _ * _ = _
  rw [mul_right_comm (_ * _ * _) (ν x), mul_right_comm (_ * _) _ (asChar k B x),
    inv_mul_cancel_right]
  rw [mul_right_comm (_ * _) (ν x), mul_assoc (ξ x)]

section Push

variable [Algebra.IsSeparable k⸨X⸩ (Extension T hT)]

/-- The induced line with a restricted, geometrically constant factor. -/
def push (χ : ContinuousQuasiChar k⸨X⸩) (q : W k⸨X⸩ →* ℂˣ) : FDRep ℂ (W k⸨X⸩) :=
  let x : ContinuousQuasiChar (Extension T hT) := χ
  (LocalWeil.frame k⸨X⸩ (Extension T hT)).rep (lift (Extension T hT) x * q.comp (inclusion k⸨X⸩ (Extension T hT)))

omit [CharP k 3] in
theorem projection (χ : ContinuousQuasiChar k⸨X⸩) (q : W k⸨X⸩ →* ℂˣ) :
    Nonempty (push T hT χ q ≅ twist (induced k⸨X⸩ (Extension T hT) χ) q) := by
  let x : ContinuousQuasiChar (Extension T hT) := χ
  obtain ⟨i⟩ := (LocalWeil.frame k⸨X⸩ (Extension T hT)).twist_rep_iso (lift (Extension T hT) x) q
  exact ⟨i.symm⟩

omit [CharP k 3] in
theorem undo (χ : ContinuousQuasiChar k⸨X⸩)
    (hν : ∀ u ∈ unitGroup k⸨X⸩, ν u = 1)
    (R : FDRep ℂ (W k⸨X⸩)) (q : W k⸨X⸩ →* ℂˣ)
    (h : Nonempty (R ≅ push T hT (χ * ν) q)) :
    Nonempty (twist (twist R (lift k⸨X⸩ ν)⁻¹) q⁻¹ ≅ induced k⸨X⸩ (Extension T hT) χ) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := projection T hT (χ * ν) q
  obtain ⟨l⟩ := unramified_induction T hT χ ν hν
  let x : ContinuousQuasiChar (Extension T hT) := χ
  have he : twist (twist (twist (twist (induced k⸨X⸩ (Extension T hT) x) (lift k⸨X⸩ ν)) q)
      (lift k⸨X⸩ ν)⁻¹) q⁻¹ = induced k⸨X⸩ (Extension T hT) x := by
    rw [twist_twist,twist_twist,twist_twist, mul_left_comm q, ← mul_assoc,
      _root_.mul_inv_cancel (lift k⸨X⸩ ν), _root_.mul_inv_cancel q,one_mul,twist_one]
  exact ⟨twistCongr (twistCongr (i ≪≫ j ≪≫ twistCongr l.symm q) _) _ ≪≫ eqToIso he⟩

def cubicSigma (χ : ContinuousQuasiChar k⸨X⸩) :=
  let x : ContinuousQuasiChar (Extension T hT) := χ
  CubicWeil.sigma k⸨X⸩ (Extension T hT) x

theorem undo_discriminant
    (hν : ∀ u ∈ unitGroup k⸨X⸩, ν u = 1)
    (R : FDRep ℂ (W k⸨X⸩))
    (h : Nonempty (R ≅ push T hT
      ((ξ * discLift T hT) * ν) (Q k))) :
    Nonempty (twist (twist R (lift k⸨X⸩ ν)⁻¹) (Q k)⁻¹ ≅ cubicSigma T hT ξ) := by
  obtain ⟨i⟩ := undo T hT ν _ hν R (Q k) h
  let χ : ContinuousQuasiChar E := ξ
  obtain ⟨j⟩ := twist_induced k⸨X⸩ (Extension T hT) χ (discriminantDet k⸨X⸩ (Extension T hT))
  exact ⟨i ≪≫ j.symm⟩

end Push

end
end GL3LLC.Fourier
