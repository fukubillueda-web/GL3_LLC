import GL3LLC.StationaryMonomialEvaluation
import GL3LLC.MixedStrictStability
import GL3LLC.IwahoriDeterminantPhase
import GL3LLC.IwahoriFourier

/-!
# Stability of the base coefficients under a parameter change

The relative difference of the uniformizer matrices has Iwahori depth
`l`. Its determinant differs from one by depth at least `⌈l/3⌉`. At an
index `i` with `3i < l`, this leaves at least one power of the maximal
ideal after taking the negative `i`th power of the uniformizers.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StrictBaseJet

open GodementJacquet Section17IwahoriPowers CubicResidueData
open StationaryFieldFormalEvaluation IwahoriDeterminantPhase

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A relative matrix congruence gives the corresponding determinant congruence. -/
theorem det_ratio (P Q : Group3 F) (hi : InIwahoriPower F (-1) (Q⁻¹).val)
    (l : ℤ) (hPQ : InIwahoriPower F (l+1) (P.val - Q.val)) (hl : 0 < l) :
    P.val.det / Q.val.det - 1 ∈ lattice F ((l+2)/3) := by
  let X := (P.val - Q.val) * (Q⁻¹).val
  have hx : InIwahoriPower F l X := by
    simpa only [add_neg_cancel_right] using IwahoriTraceDual.mul_mem F hPQ hi
  have hdet : (1 + X).det = P.val.det / Q.val.det := by
    have hinv : (Q⁻¹).val.det = Q.val.det⁻¹ := by
      change (Matrix.GeneralLinearGroup.det Q⁻¹ : F) = (Matrix.GeneralLinearGroup.det Q : F)⁻¹
      rw [map_inv, Units.val_inv_eq_inv_val]
    rw [show 1 + X = P.val * (Q⁻¹).val by
      unfold X
      rw [sub_mul, Units.mul_inv, add_sub_cancel],
      Matrix.det_mul, hinv, div_eq_mul_inv]
  have herr := lattice_antitone F (show (l+2)/3 ≤ (2*l+2)/3 by omega)
    (nonlinear_error_mem F hl hx)
  have htr := IwahoriTraceDual.trace_mem F hx
  rw [← hdet, show (1 + X).det - 1 = ((1 + X).det - (1 + X.trace)) + X.trace by abel]
  exact add_mem_lattice F herr htr

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem quotient_power (a : F) (ha : a ≠ 0) {R : ℕ} (i : Fin (R+1)) :
    a ^ (R-i.val) / a ^ R = a ^ (-(i.val : ℤ)) := by
  rw [← zpow_natCast a (R-i.val), ← zpow_natCast a R, ← zpow_sub₀ ha]
  congr 1
  omega

variable [CharZero F] (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (e : ℤ) (he : 0 < e) (h3F : ord F (3 : F) = (e : WithTop ℤ))
  (R : ℕ) (hprec : ((R+1 : ℕ) : ℤ) ≤ e)
  (rho rho' : ringOfIntegers F)
  (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
  (hrho' : (ValuativeRel.valuation F).IsUniformizer (rho' : F))
  (P Q : Group3 F) (hdet : P.val.det = (rho : F)) (hdet' : Q.val.det = (rho' : F))
  (hi : InIwahoriPower F (-1) (Q⁻¹).val) (l : ℤ)
  (hPQ : InIwahoriPower F (l+1) (P.val - Q.val))

include hdet hdet' hi hPQ in
/-- The base jet is unchanged at each index within the determinant precision. -/
theorem eq (i : Fin (R+1)) (hi' : 3*(i.val : ℤ) < l) :
    canonicalBaseJetAtRadius F e he h3F R hprec
      (basePsi F ψ hψ) (basePsi_ne_one F ψ hψ) ψ hψ rho hrho i =
    canonicalBaseJetAtRadius F e he h3F R hprec
      (basePsi F ψ hψ) (basePsi_ne_one F ψ hψ) ψ hψ rho' hrho' i := by
  have hr := det_ratio F P Q hi l hPQ (by omega)
  rw [hdet, hdet', div_sub_one hrho'.ne_zero,
    div_mem_lattice_iff F _ _ 1 ((l+2)/3) (ord_uniformizer F hrho'), add_comm] at hr
  have hp := MixedStrictStability.compatible_uniformizer_zpow_close F (rho' : F) (rho : F)
    ((l+2)/3) (ord_uniformizer F hrho') (ord_uniformizer F hrho) hr (-(i.val : ℤ))
  apply CorrectionJets.teichScaledCoefficient_unique
  intro z
  rw [canonicalBaseJetAtRadius_spec, quotient_power F _ hrho.ne_zero i,
    quotient_power F _ hrho'.ne_zero i]
  have hz : (teichmuller F z : F) ∈ lattice F 0 :=
    (mem_lattice_zero_iff F).mpr (teichmuller F z).property
  have htriv := (ψ.trivialOnLattice_iff 1).mpr (by omega) _
    (lattice_antitone F (by omega) (mul_mem_lattice F hz hp))
  rw [mul_sub] at htriv
  have hchar := ContinuousAddChar.map_add_eq_mul ψ.character
    ((teichmuller F z : F) * (rho : F) ^ (-(i.val : ℤ)) -
      (teichmuller F z : F) * (rho' : F) ^ (-(i.val : ℤ)))
    ((teichmuller F z : F) * (rho' : F) ^ (-(i.val : ℤ)))
  rw [sub_add_cancel, htriv, one_mul] at hchar
  rw [hchar]

end GL3LLC.StrictBaseJet
