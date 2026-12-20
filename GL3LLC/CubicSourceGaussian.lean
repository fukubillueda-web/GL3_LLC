import GL3LLC.CubicSourceUnits
import GL3LLC.CubicTwistResidue

/-!
# The source Gaussian and the stationary Gaussian of a norm

The leading norm residue is a cube by the principal-unit congruence. The
change of variable in a quadratic sum absorbs this cube, while the factor
of two gives the inverse phase in residue characteristic three.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicSourceGaussian

open CubicResidueData CubicTwistResidue CubicQuadraticGauss StationaryGaussianFactor

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (S : ℕ) (x : Eˣ) (hx : ord E (x : E) = ((-(S : ℤ)) : WithTop ℤ))

/-- The residue Gaussian of the source at depth `S`. -/
noncomputable def factor : ℂ :=
  letI := residueFieldFintype F
  if Even S then G (ResidueField F) (basePsi F ψ hψ)
    ((commonResidue F E hdeg hres).symm (residueMap E (leadingUnit E pi hpi S (x : E) hx)))
  else 1

include hres hx in
theorem norm_order : ord F (normUnits F E x : F) = ((-(S : ℤ)) : WithTop ℤ) := by
  rw [coe_normUnits, ord_norm, hres, one_nsmul, hx]

include hdeg hres in
private theorem residue_norm (a : ringOfIntegers E) (ha : (a : E) ≠ 0) :
    residueMap F (integralNorm F E a) =
      ((commonResidue F E hdeg hres).symm (residueMap E a)) ^ 3 := by
  let b := algebraMap (ringOfIntegers F) (ringOfIntegers E) (integralNorm F E a)
  apply (commonResidue F E hdeg hres).injective
  rw [map_pow, RingEquiv.apply_symm_apply, ← map_pow, commonResidue_apply]
  have hb : extensionResidueMap F E (residueMap F (integralNorm F E a)) =
      residueMap E b :=
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation E) (integralNorm F E a)
  rw [hb, eq_comm, residueMap_eq_residueMap_iff, Subring.coe_pow]
  let u := Units.mk0 (a : E) ha
  have hu := (mem_unitFiltration_succ_iff_sub_mem_lattice E 0 _).mp
    (CubicSourceUnits.cube_div_norm_mem F E hdeg hres u)
  rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val] at hu
  have hcoe : (b : E) = algebraMap F E (integralNorm F E a : F) := rfl
  rw [coe_integralNorm] at hcoe
  change (a : E)^3 / algebraMap F E (LanglandsFirstMainLemma.norm F E (a : E)) - 1 ∈ lattice E 1 at hu
  rw [← hcoe] at hu
  have hb₀ : (b : E) ≠ 0 := by
    rw [hcoe]
    exact (Units.map (algebraMap F E).toMonoidHom (normUnits F E u)).ne_zero
  have hmul := mul_mem_lattice E hu ((mem_lattice_zero_iff E).mpr b.property)
  rwa [sub_mul, div_mul_cancel₀ _ hb₀, one_mul, add_zero] at hmul

private theorem G_cube (k : Type) [Field k] [Fintype k]
    (Ψ : FiniteAddChar k) (a : k) (ha : a ≠ 0) :
    G k Ψ (a ^ 3) = G k Ψ a := by
  unfold G
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun z => ?_)
  change Ψ (a^3 * z^2) = Ψ (a * (a * z)^2)
  congr 1
  ring

private theorem G_fourth (k : Type) [Field k] [Fintype k] [CharP k 3]
    (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1) (a : k) (ha : a ≠ 0) :
    G k Ψ a ^ 4 = 1 := by
  have hchar : ringChar k ≠ 2 := by rw [ringChar.eq k 3]; norm_num
  rw [show 4 = 2 * 2 by rfl, pow_mul, G_sq k hchar Ψ hΨ a ha,
    finiteQuadraticChar_sq k (neg_ne_zero.mpr one_ne_zero)]

include hpi hx in
private theorem leading_ne_zero : residueMap E (leadingUnit E pi hpi S (x : E) hx) ≠ 0 := by
  rw [Ne, residueMap_eq_zero_iff, mem_lattice]
  change ¬ ((1 : ℤ) : WithTop ℤ) ≤ ord E ((x : E) * (pi : E) ^ S)
  rw [ord_mul, hx, ord_pow, ord_uniformizer E hpi]
  norm_cast
  simp

variable [CharP (ResidueField F) 3]

theorem factor_fourth : factor F E hdeg hres pi hpi ψ hψ S x hx ^ 4 = 1 := by
  letI := residueFieldFintype F
  unfold factor
  split
  · exact G_fourth _ _ (basePsi_ne_one F ψ hψ) _
      ((map_ne_zero_iff _ (commonResidue F E hdeg hres).symm.injective).mpr
        (leading_ne_zero E pi hpi S x hx))
  · exact one_pow _

/-- The stationary Gaussian of the norm is the inverse source Gaussian. -/
theorem stationary_norm :
    stationaryGaussian F ψ (integralNorm F E pi) S (normUnits F E x : F) =
      (factor F E hdeg hres pi hpi ψ hψ S x hx)⁻¹ := by
  letI := residueFieldFintype F
  rcases Nat.even_or_odd S with heven | hodd
  · have hchar : residueCharacteristic F = 3 := ringChar.eq _ 3
    have h2 : ord F (2 : F) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
        (by rw [hchar]; norm_num)
    have hlead (z : ResidueField F) :
        (ψ.character ((teichmuller F z : F) * (integralNorm F E pi : F) ^ (-(0 : ℤ))) : ℂ) =
          basePsi F ψ hψ (1 * z) := by
      simpa using basePsi_normalization F ψ hψ z
    have hρ : (ValuativeRel.valuation F).IsUniformizer (integralNorm F E pi : F) := by
      rw [coe_integralNorm]
      exact CubicNormResidue.norm_uniformizer F E hres _ hpi
    obtain ⟨a, ha, _, hne, _, hg⟩ :=
      StationaryGaussianResidue.exists_stationaryGaussian_residue F ψ 0 S (Nat.zero_le _)
        (by simpa using heven) (by simpa using hψ) (integralNorm F E pi) hρ h2
        (CubicDiscriminantCharacter.residue_char_ne_two F hchar)
        (basePsi F ψ hψ) 1 hlead _ (norm_order F E hres S x hx)
    let z := leadingUnit E pi hpi S (x : E) hx
    let t := (commonResidue F E hdeg hres).symm (residueMap E z)
    have hz : (z : E) ≠ 0 := mul_ne_zero x.ne_zero (pow_ne_zero _ hpi.ne_zero)
    have ht : t ≠ 0 :=
      (map_ne_zero_iff _ (commonResidue F E hdeg hres).symm.injective).mpr
        (leading_ne_zero E pi hpi S x hx)
    have ha' : a = integralNorm F E z := by
      apply Subtype.ext
      rw [ha, coe_normUnits, coe_integralNorm, coe_integralNorm]
      change _ = LanglandsFirstMainLemma.norm F E ((x : E) * (pi : E)^S)
      rw [map_mul, map_pow]
    have hcube : residueMap F a = t^3 := by
      rw [ha']
      exact residue_norm F E hdeg hres z hz
    have hgauss : stationaryGaussian F ψ (integralNorm F E pi) S (normUnits F E x : F) =
        G (ResidueField F) (basePsi F ψ hψ) (residueMap F a / 2) := by
      simpa only [Nat.sub_zero, one_mul, G, residueCard] using hg
    have hfactor : factor F E hdeg hres pi hpi ψ hψ S x hx =
        G (ResidueField F) (basePsi F ψ hψ) (residueMap F a / 2) ^ 3 := by
      rw [G_div_two_cube _ _ (basePsi_ne_one F ψ hψ) _ hne, hcube, G_cube _ _ t ht]
      exact if_pos heven
    have hfour := factor_fourth F E hdeg hres pi hpi ψ hψ S x hx
    have hfn : factor F E hdeg hres pi hpi ψ hψ S x hx ≠ 0 := by
      intro hzero
      simp [hzero] at hfour
    rw [← mul_eq_one_iff_eq_inv₀ hfn, hgauss, hfactor, ← pow_succ']
    exact G_fourth _ _ (basePsi_ne_one F ψ hψ) _
      (div_ne_zero hne (Ring.two_ne_zero (CubicDiscriminantCharacter.residue_char_ne_two F hchar)))
  · rw [stationaryGaussian_of_odd F ψ _ hodd, factor, if_neg (Nat.not_even_iff_odd.mpr hodd),
      inv_one]

end GL3LLC.CubicSourceGaussian
