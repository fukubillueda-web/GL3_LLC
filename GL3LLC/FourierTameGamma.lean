import GL3LLC.FourierKummer
import GL3LLC.FourierTameAdapted
import GL3LLC.CubicQuadraticPullback
import GL3LLC.ClassicalWeilReciprocity

/-!
# Norm pullback of the source character under a tame substitution

The conic norm identity gives a kernel inclusion for quadratic symbols.
An unramified quadratic test detects a uniformizer norm and turns this
inclusion into equality. For the wild character, the map of algebraic
closures carries both Witt roots and Weil displacements across the cover.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.TamePower

open ClassicalQuadraticNormCharacter QuadraticNormCharacterProperties
open LaurentEmbedding WittPolar LocalWeil

noncomputable section

section Quadratic

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hf : ringChar (ResidueField F) ≠ 2) (he : ringChar (ResidueField E) ≠ 2)

/-- A uniformizer is detected by some unit radicand. -/
private theorem detects_parameter (π : Fˣ) (hπ : ord F (π:F) = 1) :
    ∃ b : Fˣ, quadraticNormCharacter F hf b π ≠ 1 := by
  letI := residueFieldFintype F
  by_contra! h
  apply finiteQuadraticChar_ne_one _ hf
  ext z
  let u := teichmullerUnits F z
  have hr : residueMap F (u : ringOfIntegers F) = z := residueMap_teichmuller _ _
  have hu : integralUnit F 1 = 1 := map_one (Units.map (ringOfIntegers F).subtype.toMonoidHom)
  have hs := quadraticNormCharacter_tame F hf (integralUnit F u) π
    ((ord_eq_one_iff_isUniformizer _ _).mp hπ) u 1 0 1 (by simp)
  rw [hr, hu, one_mul, zpow_one, h] at hs
  simpa using hs.symm

private theorem quadratic_pull_of_detected (b : Fˣ) (π : Eˣ)
    (hπ : quadraticNormCharacter F hf b (normUnits F E π) ≠ 1) :
    (quadraticNormCharacter F hf b).compNorm (S := E) =
      quadraticNormCharacter E he (Units.map (algebraMap F E).toMonoidHom b) := by
  let χ := quadraticNormCharacter F hf b
  let η := quadraticNormCharacter E he (Units.map (algebraMap F E).toMonoidHom b)
  have hk (x : Eˣ) (hx : η x = 1) : χ (normUnits F E x) = 1 := by
    obtain ⟨v,w,hx'⟩ := (quadraticNormCharacter_norm_iff E he _ x).mp hx
    apply (quadraticNormCharacter_norm_iff F hf _ _).mpr
    rw [coe_normUnits, hx']
    exact CubicQuadraticPullback.norm_conic F E (b:F) v w
  apply quadraticCharacters_ext_of_eq_one_iff E (χ.compNorm (S := E)) η (fun x =>
    quadraticNormCharacter_sq F hf b (normUnits F E x)) (quadraticNormCharacter_sq E he _)
  intro x
  refine ⟨fun hx => ?_, hk x⟩
  change χ (normUnits F E x) = 1 at hx
  have hs (u : Eˣ) (hu : η u ≠ 1) : η u = -1 :=
    (Units.sq_eq_sq_iff_eq_or_eq_neg.mp (show η u ^ 2 = (1 : ℂˣ)^2 by
      rw [one_pow]; exact quadraticNormCharacter_sq E he _ _)).resolve_left hu
  by_contra hx'
  have h := hk (π * x) (by rw [map_mul,hs π (mt (hk π) hπ),hs x hx']; simp)
  rw [map_mul, map_mul, hx, mul_one] at h
  exact hπ h

/-- Quadratic projection formula for a finite extension of residue degree
one. Multiplying by a detecting radicand handles even the case where the
original character becomes trivial on the norm subgroup. -/
theorem quadratic_pull (hres : residueDegree F E = 1) (b : Fˣ) :
    (quadraticNormCharacter F hf b).compNorm (S := E) =
      quadraticNormCharacter E he (Units.map (algebraMap F E).toMonoidHom b) := by
  obtain ⟨p,hp,_⟩ :=
    exists_uniformizer_and_algebra_adjoin_eq_top_of_residueDegree_eq_one F E hres
  let π := Units.mk0 (p:E) hp.ne_zero
  have hπ : ord F (normUnits F E π : F) = 1 := by
    rw [coe_normUnits, norm_apply, ord_norm, hres, one_nsmul]
    exact ord_uniformizer E hp
  by_cases h : quadraticNormCharacter F hf b (normUnits F E π) = 1
  · obtain ⟨c,hc⟩ := detects_parameter F hf _ hπ
    have hcb : quadraticNormCharacter F hf (c*b) (normUnits F E π) ≠ 1 := by
      rw [quadraticNormCharacter_mul, ContinuousMonoidHom.mul_apply, h, mul_one]
      exact hc
    have hc' := quadratic_pull_of_detected F E hf he c π hc
    have hcb' := quadratic_pull_of_detected F E hf he (c*b) π hcb
    rw [map_mul, quadraticNormCharacter_mul, quadraticNormCharacter_mul, ← hc'] at hcb'
    apply ContinuousMonoidHom.ext
    intro x
    exact mul_left_cancel (a := quadraticNormCharacter F hf c (normUnits F E x))
      (DFunLike.congr_fun hcb' x)
  exact quadratic_pull_of_detected F E hf he _ π h

end Quadratic

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  (a : ℕ) (hmod : a ≡ 1 [MOD 3]) (U : k⸨X⸩) (hU : 0 < U.order) (hu : U.order = a)

section Witt

local notation "F" => k⸨X⸩
local notation "E" => Extension U hU

/-- Reciprocity transports every Witt character under a separable
Laurent substitution. -/
theorem character_pull [Algebra.IsSeparable F E] {n : ℕ} (w : WittPolar.Vector k n) :
    character (mapW (n+1) (embed U hU).toRingHom w) = normLine U hU (character w) := by
  let σ := closureEquiv F E
  let d : Geometric k n →+* Geometric k n :=
    mapW (n+1) σ.toRingEquiv.toRingHom
  let w' := mapW (n+1) (embed U hU).toRingHom w
  obtain ⟨y,hy⟩ := (character_spec w').1
  have hd : Root w (d y) := by
    have hf : d (mapW (n+1) (frobenius (AlgebraicClosure F) 3) y) =
        mapW (n+1) (frobenius (AlgebraicClosure F) 3) (d y) := by
      apply TruncatedWittVector.ext
      intro i
      exact map_pow σ (y.coeff i) 3
    unfold Root at hy ⊢
    rw [← hf, ← map_sub, hy]
    apply TruncatedWittVector.ext
    intro i
    change σ (algebraMap E (AlgebraicClosure E) (algebraMap F E (w.coeff i))) =
      algebraMap F (AlgebraicClosure F) (w.coeff i)
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨g,rfl⟩ := (reciprocity E).1 x
  obtain ⟨z,hz⟩ := ((character_spec w').2 y hy g).1
  have hdz : Displacement (inclusion F E g) (d y) z := by
    have hg : d (mapW (n+1) g.val.toRingEquiv.toRingHom y) =
        mapW (n+1) (inclusion F E g).val.toRingEquiv.toRingHom (d y) := by
      apply TruncatedWittVector.ext
      intro i
      exact (inclusion_apply F E g (y.coeff i)).symm
    unfold Displacement at hz ⊢
    rw [← hg, ← map_sub]
    exact (congrArg d hz).trans (map_natCast d z)
  have h := ((character_spec w).2 _ hd _).2 z hdz
  rw [recMap_inclusion] at h
  exact Units.ext ((((character_spec w').2 y hy g).2 z hz).trans h.symm)

theorem asChar_pull [Algebra.IsSeparable F E] (β : F) :
    asChar k (embed U hU β) = normLine U hU (asChar k β) := by
  rw [← character_last 0, ← character_last 0 β, ← character_pull]
  congr 1
  apply TruncatedWittVector.ext
  intro i
  rw [show i = Fin.last 0 by omega, mapW_coeff, last_coeff_last, last_coeff_last]
  rfl

end Witt

variable (m : ℕ) (hp : ¬ 3 ∣ m) (β : k⸨X⸩) (hβ : β ≠ 0)

include hmod in
theorem kummer_pull :
    kummer (a*m) (Nat.prime_three.not_dvd_mul (by unfold Nat.ModEq at hmod; omega) hp)
      (embed U hU β) ((map_ne_zero_iff _ (embed U hU).injective).mpr hβ) =
    normLine U hU (kummer m hp β hβ) := by
  have hc : ringChar (ResidueField k⸨X⸩) ≠ 2 := by rw [ringChar.eq _ 3]; decide
  have ha : (a : k⸨X⸩) = 1 := by simpa using (CharP.natCast_eq_natCast k⸨X⸩ 3).mpr hmod
  have hc' : ringChar (ResidueField (Extension U hU)) ≠ 2 := hc
  have h := quadratic_pull k⸨X⸩ (Extension U hU) hc hc' (Extension.residue U hU)
    (radicand m hp β hβ)
  refine Eq.trans ?_ h.symm
  apply congrArg (quadraticNormCharacter k⸨X⸩ hc)
  apply Units.ext
  change -((a*m : ℕ) : k⸨X⸩) * embed U hU β = embed U hU (-(m:k⸨X⸩) * β)
  rw [Nat.cast_mul, ha, one_mul, map_mul, map_neg, map_natCast]

include hmod hu in
/-- The full source line Γ pulls back by norm, including the value on a
uniformizer. No monomial hypothesis on the substitution U is needed. -/
theorem gamma_pull (ξ : ContinuousQuasiChar k⸨X⸩) :
    gamma (a*m) (Nat.prime_three.not_dvd_mul (by unfold Nat.ModEq at hmod; omega) hp)
      (embed U hU β) ((map_ne_zero_iff _ (embed U hU).injective).mpr hβ) (normLine U hU ξ) =
    normLine U hU (gamma m hp β hβ ξ) := by
  letI : Algebra.IsSeparable k⸨X⸩ (Extension U hU) :=
    prime_to_three_separable _ _ (ringChar.eq _ 3) (by
      rw [Extension.degree, hu, Int.toNat_natCast]
      unfold Nat.ModEq at hmod
      omega)
  rw [gamma, gamma, kummer_pull a hmod U hU m hp β hβ, ← map_neg, asChar_pull]
  rfl

end
end GL3LLC.Fourier.TamePower
