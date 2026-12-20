import GL3LLC.WittStandard
import GL3LLC.FourierAdaptedConductor
import GL3LLC.QuadraticNormCharacterProperties

/-!
# The character entering the Fourier transform

Both the Artin–Schreier and the quadratic Kummer factor are evaluated
on the actual multiplicative group of the Laurent series field.
The Kummer factor is the quadratic norm character of the indicated
radicand. Its invariance uses the norm conic and a square witness.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open ClassicalQuadraticNormCharacter QuadraticNormCharacterProperties WittPolar
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  (m : ℕ) (hp : ¬ 3 ∣ m) (β : k⸨X⸩) (hβ : β ≠ 0)

private theorem odd_residue (k : Type) [Field k] [Finite k] [CharP k 3] :
    ringChar (ResidueField k⸨X⸩) ≠ 2 := by rw [ringChar.eq _ 3]; decide

omit [Finite k] in
def radicand : k⸨X⸩ˣ :=
  Units.mk0 (-(m : k⸨X⸩) * β)
    (mul_ne_zero (neg_ne_zero.mpr ((CharP.cast_eq_zero_iff k⸨X⸩ 3 m).not.mpr hp)) hβ)

def kummer : ContinuousQuasiChar k⸨X⸩ :=
  quadraticNormCharacter _ (odd_residue k) (radicand m hp β hβ)

theorem kummer_sq : (kummer m hp β hβ) ^ 2 = 1 := by
  apply ContinuousMonoidHom.ext
  intro u
  rw [ContinuousMonoidHom.pow_apply]
  exact quadraticNormCharacter_sq _ _ _ _

theorem kummer_tame : QuasiCharTrivialOnUnitFiltration _ (kummer m hp β hβ) 1 :=
  square_tame _ (ringChar.eq _ 3) _ (kummer_sq m hp β hβ)

theorem kummer_eq (β' : k⸨X⸩) (hβ' : β' ≠ 0) (v : k⸨X⸩ˣ)
    (hv : (v : k⸨X⸩)^2 = β'/β) : kummer m hp β' hβ' = kummer m hp β hβ := by
  apply quadraticNormCharacter_eq_of_mul_sq _ _ _ _ _ v.ne_zero
  change -(m : k⸨X⸩) * β' = -(m : k⸨X⸩) * β * (v : k⸨X⸩)^2
  rw [hv,mul_assoc,mul_div_cancel₀ _ hβ]

/-- The character Γ from the Fourier construction, before tame induction. -/
def gamma (ξ : ContinuousQuasiChar k⸨X⸩) :=
  ξ * asChar k (-β) * kummer m hp β hβ

/-- Recover the inducing character at a new value of β from Γ. -/
def recover (Γ : ContinuousQuasiChar k⸨X⸩) :=
  Γ * asChar k β * (kummer m hp β hβ)⁻¹

omit [Finite k] [CharP k 3] in
private theorem inverse_eval (χ : ContinuousQuasiChar k⸨X⸩) (x : k⸨X⸩ˣ) :
    χ⁻¹ x = (χ x)⁻¹ := rfl

theorem gamma_recover (Γ : ContinuousQuasiChar k⸨X⸩) :
    gamma m hp β hβ (recover m hp β hβ Γ) = Γ := by
  unfold gamma recover
  rw [asChar_neg]
  apply ContinuousMonoidHom.ext
  intro x
  simp only [ContinuousMonoidHom.mul_apply,inverse_eval]
  rw [mul_right_comm (_ * _), inv_mul_cancel_right, mul_inv_cancel_right]

theorem recover_change (ξ : ContinuousQuasiChar k⸨X⸩) (β' : k⸨X⸩) (hβ' : β' ≠ 0)
    (v : k⸨X⸩ˣ) (hv : (v : k⸨X⸩)^2 = β'/β) :
    recover m hp β' hβ' (gamma m hp β hβ ξ) = ξ * asChar k (β'-β) := by
  unfold recover gamma
  rw [kummer_eq m hp β hβ β' hβ' v hv,sub_eq_add_neg,asChar_add]
  apply ContinuousMonoidHom.ext
  intro x
  simp only [ContinuousMonoidHom.mul_apply,inverse_eval]
  rw [mul_right_comm (_ * _), mul_inv_cancel_right, mul_right_comm (ξ x),mul_assoc]

theorem gamma_conductor (ho : ord k⸨X⸩ β = ↑(-(m:ℤ))) (ξ : ContinuousQuasiChar k⸨X⸩)
    (hξ : QuasiCharTrivialOnUnitFiltration _ ξ m) :
    IsMultiplicativeConductor _ (gamma m hp β hβ ξ) (m+1) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (by simp [h])
  exact product_conductor _ m hm ξ _ _ hξ
    (asChar_conductor k (-β) m hm hp (by rwa [ord_neg])) (kummer_tame m hp β hβ)

theorem gamma_swan (ho : ord k⸨X⸩ β = ↑(-(m:ℤ))) (ξ : ContinuousQuasiChar k⸨X⸩)
    (hξ : QuasiCharTrivialOnUnitFiltration _ ξ m) :
    sw (gamma m hp β hβ ξ) = m := by
  unfold sw gamma
  rw [(canonicalLocalQuasiCharData _ _).isConductor.unique
    (gamma_conductor m hp β hβ ho ξ hξ),Nat.add_sub_cancel]

theorem gamma_standard (ho : ord k⸨X⸩ β = ↑(-(m:ℤ))) (ξ : ContinuousQuasiChar k⸨X⸩)
    (hξ : QuasiCharTrivialOnUnitFiltration _ ξ m) :
    ∃ a : WittPolar.Vector k m, Standard a ∧ Fil m a ∧ m = weight a ∧
      Represents a (gamma m hp β hβ ξ) := by
  have hs := gamma_swan m hp β hβ ho ξ hξ
  have hh := standard_representative (gamma m hp β hβ ξ)
  rw [hs] at hh
  obtain ⟨a,⟨ha,hf,hr⟩,_⟩ := hh
  exact ⟨a,ha,hf,hs.symm.trans (hr.weight_eq ha).symm,hr⟩

theorem represents_recover {n : ℕ} (a : WittPolar.Vector k n) (Γ : ContinuousQuasiChar k⸨X⸩)
    (hr : Represents a Γ) :
    Represents (a + last n β) (recover m hp β hβ Γ) := by
  apply (represents_iff _ _).mpr
  intro u hu
  rw [character_add,character_last]
  change Γ u * asChar k β u * (kummer m hp β hβ u)⁻¹ = character a u * asChar k β u
  rw [kummer_tame m hp β hβ u hu,inv_one,mul_one,(represents_iff a Γ).mp hr u hu]

end
end GL3LLC.Fourier
