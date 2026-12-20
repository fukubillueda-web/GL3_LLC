import GL3LLC.FourierDeterminant
import GL3LLC.WeilCentralScale

/-!
# The determinant–epsilon identity for an irreducible Weil representation

All fields here have the displayed equal-characteristic coordinate.
In rank greater than one the inertia correction vanishes and the
additive scaling from dt/t to dt gives the value of the determinant
at t. In characteristic three this uses precisely laurentPsi.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil CubicInductionConstant CubicResidueData

noncomputable section

theorem additive_ext {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ φ : LocalAddCharData F}
    (h : ∀ x, (ψ.character x : ℂ) = (φ.character x : ℂ)) : ψ = φ := by
  have e := ContinuousAddChar.ext (fun x => Units.ext (h x))
  cases ψ with
  | mk f a hf =>
    cases φ with
    | mk g b hg =>
      change f = g at e
      subst g
      cases hf.unique hg
      rfl

theorem sign_cancel (n : ℕ) (x : ℂ) :
    (-1 : ℂ)^n * ((-1 : ℂ)^n * x) = x := by
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

variable (k : Type) [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

def logDt (hψ : ψ ≠ 1) : LocalAddCharData k⸨X⸩ :=
  scaleAddCharData _ (dt k ψ hψ) (parameterUnit k)⁻¹

theorem logDt_apply (x : k⸨X⸩) :
    ((logDt k ψ hψ).character x : ℂ) = residuePsi k ψ (x.coeff 0) := by
  rw [logDt, scaleAddCharData_character_apply, dt, psiDt_apply,
    Units.val_inv_eq_inv_val,parameterUnit_val,HahnSeries.inv_single,
    HahnSeries.coeff_single_mul,inv_one,one_mul,sub_self]

theorem dt_scale : scaleAddCharData _ (logDt k ψ hψ) (parameterUnit k) = dt k ψ hψ := by
  apply additive_ext
  intro x
  rw [scaleAddCharData_character_apply,logDt,scaleAddCharData_character_apply,
    Units.val_inv_eq_inv_val,inv_mul_cancel_left₀ (parameterUnit k).ne_zero]

variable (V : FDRep ℂ (W k⸨X⸩)) (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V)

theorem fourierD_ne_zero : fourierD k ψ V hs hi ≠ 0 :=
  (determinantCharacter _ _).ne_zero

include hs hi hψ in
theorem artin_total :
    Module.finrank ℂ V + swan k⸨X⸩ V =
      artinConductor k⸨X⸩ V + Module.finrank ℂ (inertiaFixed k⸨X⸩ V) := by
  obtain ⟨hu,_,hf⟩ := normalize_spec k V hs hi
  have h := total_rank k ψ hψ V hs _ hu hf
  exact h.1.symm.trans h.2

include hs hi hψ in
/-- Theorem (unified-cubic-epsilon-bridge), for every rank greater than one. -/
theorem determinant_epsilon (hd : 1 < Module.finrank ℂ V) :
    let N := swan k⸨X⸩ V + Module.finrank ℂ V
    fourierD k ψ V hs hi = (-1 : ℂ)^N * (residueCard k⸨X⸩ : ℂ)^((N:ℂ)/2) *
      (determinantCharacter V (atParameter k) : ℂ) * (central k⸨X⸩ V (logDt k ψ hψ) : ℂ) := by
  intro N
  have h := phi_numerical k ψ hψ V hs hi
  have ha := artin_total k ψ hψ V hs hi
  have hz := inertiaFixed_eq_bot _ _ hi hd
  rw [hz,finrank_bot,add_zero,Nat.add_comm] at ha
  letI : Subsingleton (inertiaFixed k⸨X⸩ V) := Submodule.subsingleton_iff_eq_bot.mpr hz
  have he := central_scale_at V hs (logDt k ψ hψ) (atParameter k)
  rw [atParameter_rec,dt_scale] at he
  rw [phi,numerical,LinearMap.det_eq_one_of_subsingleton,mul_one,he,Units.val_mul,← ha,
    Nat.add_comm (Module.finrank ℂ V)] at h
  rw [← sign_cancel N (fourierD k ψ V hs hi)]
  change (-1 : ℂ)^N * fourierD k ψ V hs hi = _ at h
  rw [h]
  ring

section Three

variable [CharP k 3]

theorem logDt_eq : logDt k standardPsi0 standard_ne_one = laurentPsi k := by
  apply additive_ext
  intro x
  rw [logDt_apply,laurentPsi_apply]
  rfl

include hs hi in
theorem determinant_epsilon_three (hd : Module.finrank ℂ V = 3) :
    let N := swan k⸨X⸩ V + 3
    fourierD k standardPsi0 V hs hi = (-1 : ℂ)^N * (Nat.card k : ℂ)^((N:ℂ)/2) *
      (determinantCharacter V (atParameter k) : ℂ) * (central k⸨X⸩ V (laurentPsi k) : ℂ) := by
  have hc : residueCard k⸨X⸩ = Nat.card k := by
    letI := residueFieldFintype k⸨X⸩
    rw [← Nat.card_congr (CloseFields.laurentResidue k).symm.toEquiv,Nat.card_eq_fintype_card]
    rfl
  have h := determinant_epsilon k standardPsi0 standard_ne_one V hs hi (by omega)
  dsimp only at h
  rw [hd,logDt_eq,hc] at h
  exact h

end Three
end
end GL3LLC.Fourier
