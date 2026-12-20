import GL3LLC.FourierCriticalProduct
import GL3LLC.FourierJetTrace

/-!
# Monic cycles in coefficient coordinates

A degree m+1 monic polynomial away from zero has a unique normalization
with constant coefficient one. Its multiplicative trace is the quotient
of the parameter contribution by the value of the monic polynomial.
-/

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open HahnSeries CloseFields FourierNewton

noncomputable section

variable {k : Type} [Field k]

/-- Monic degree d polynomials whose associated cycles avoid zero. -/
abbrev MonicCycle (k : Type) [Field k] (d : ℕ) :=
  {P : k[X] // P.Monic ∧ P.natDegree = d ∧ P.coeff 0 ≠ 0}

private def monicOfTuple (m : ℕ) (p : Fin m → k) (a : kˣ) : k[X] :=
  ∑ i ∈ Finset.range (m+2), Polynomial.monomial i (coeffs m p a i / (a : k))

private theorem monicOfTuple_coeff (m : ℕ) (p : Fin m → k) (a : kˣ) (j : ℕ) :
    (monicOfTuple m p a).coeff j = coeffs m p a j / (a : k) := by
  simp only [monicOfTuple, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  · rw [coeffs_above m p a (by omega), zero_div]

private def tupleCycle (m : ℕ) (p : Fin m → k) (a : kˣ) : MonicCycle k (m+1) := by
  have ht : (monicOfTuple m p a).coeff (m+1) = 1 := by
    rw [monicOfTuple_coeff, coeffs_top, div_self a.ne_zero]
  have hd : (monicOfTuple m p a).natDegree = m+1 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [ht]; exact one_ne_zero)
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [monicOfTuple_coeff, coeffs_above m p a hj, zero_div]
  refine ⟨monicOfTuple m p a, ?_, hd, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, ht]
  · rw [monicOfTuple_coeff, coeffs_zero]
    exact div_ne_zero one_ne_zero a.ne_zero

private def cycleTuple (m : ℕ) (Q : MonicCycle k (m+1)) : (Fin m → k) × kˣ :=
  (fun i => Q.val.coeff (i.val+1) / Q.val.coeff 0,
    (Units.mk0 (Q.val.coeff 0) Q.property.2.2)⁻¹)

/-- The leading coefficient in the constant-term-one normalization is
the inverse of the constant coefficient in the monic normalization. -/
def cycleEquiv (k : Type) [Field k] (m : ℕ) :
    ((Fin m → k) × kˣ) ≃ MonicCycle k (m+1) where
  toFun x := tupleCycle m x.1 x.2
  invFun := cycleTuple m
  left_inv := by
    rintro ⟨p,a⟩
    apply Prod.ext
    · funext i
      change (monicOfTuple m p a).coeff (i.val+1) / (monicOfTuple m p a).coeff 0 = p i
      rw [monicOfTuple_coeff, monicOfTuple_coeff, coeffs_entry, coeffs_zero,
        div_div_div_cancel_right₀ a.ne_zero, div_one]
    · apply Units.ext
      change ((monicOfTuple m p a).coeff 0)⁻¹ = (a : k)
      rw [monicOfTuple_coeff, coeffs_zero, one_div, inv_inv]
  right_inv := by
    intro Q
    apply Subtype.ext
    apply Polynomial.ext
    intro j
    change (monicOfTuple m (cycleTuple m Q).1 (cycleTuple m Q).2).coeff j = Q.val.coeff j
    rw [monicOfTuple_coeff]
    cases j with
    | zero =>
      rw [coeffs_zero, one_div]
      exact inv_inv _
    | succ j =>
      rcases lt_trichotomy j m with hj | rfl | hj
      · rw [coeffs, dif_pos hj]
        exact div_inv_eq_mul _ _ |>.trans (div_mul_cancel₀ _ Q.property.2.2)
      · rw [coeffs_top, div_self (cycleTuple _ Q).2.ne_zero]
        exact Q.property.1.leadingCoeff.symm.trans (congrArg Q.val.coeff Q.property.2.1)
      · rw [coeffs_above m _ _ (by omega), zero_div,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Q.property.2.1]; omega)]

theorem cycleEquiv_coeff (m : ℕ) (p : Fin m → k) (a : kˣ) (j : ℕ) :
    ((cycleEquiv k m (p,a)).val).coeff j = coeffs m p a j / (a : k) :=
  monicOfTuple_coeff m p a j

theorem cycleEquiv_normalized (m : ℕ) (p : Fin m → k) (a : kˣ) (j : ℕ) :
    (cycleEquiv k m (p,a)).val.coeff (m+1-j) = normalized m p a j :=
  cycleEquiv_coeff m p a (m+1-j)

theorem cycleEquiv_symm (m : ℕ) (Q : MonicCycle k (m+1)) :
    (cycleEquiv k m).symm Q =
      (fun i => Q.val.coeff (i.val+1) / Q.val.coeff 0,
        (Units.mk0 (Q.val.coeff 0) Q.property.2.2)⁻¹) := rfl

theorem polynomialEval_eq_coe (P : k[X]) :
    polynomialEval k P = HahnSeries.ofPowerSeries ℤ k (P : PowerSeries k) := by
  have he : polynomialEval k =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [polynomialEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
    · rw [polynomialEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.comp_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, HahnSeries.ofPowerSeries_X,
        parameterUnit_val]
  rw [he]
  rfl

theorem polynomialUnit_coeff (P : k[X]) (hp : P ≠ 0) (j : ℕ) :
    (polynomialUnit P : k⸨X⸩).coeff j = P.coeff j := by
  rw [polynomialUnit_val _ hp, polynomialEval_eq_coe,
    HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe]

variable [Finite k]

theorem polynomialUnit_cycleEquiv (m : ℕ) (p : Fin m → k) (a : kˣ) :
    polynomialUnit (cycleEquiv k m (p,a)).val =
      (cycleUnit m p a).val / constantUnit k a := by
  apply Units.ext
  rw [Units.val_div_eq_div_val, constantUnit_coe, div_eq_mul_inv, inv_single, neg_zero]
  apply HahnSeries.ext
  funext i
  rw [coeff_mul_single, sub_zero]
  have hQ := (cycleEquiv k m (p,a)).property.1.ne_zero
  by_cases hi : i < 0
  · have hu : ord k⸨X⸩ ((cycleUnit m p a).val : k⸨X⸩) = ↑(0 : ℤ) :=
      (mem_unitGroup_iff_ord_eq_zero _ _).mp (cycleUnit m p a).property
    rw [polynomialUnit_val _ hQ, polynomialEval_eq_coe, PowerSeries.coeff_coe, if_pos hi,
      coeff_zero_of_mem_lattice k ((mem_lattice _).mpr hu.ge) hi, zero_mul]
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  rw [polynomialUnit_coeff _ hQ, cycleEquiv_coeff, cycleUnit_coeff, div_eq_mul_inv]

theorem cycleTrace_eq (χ : LocalQuasiCharData k⸨X⸩) (m : ℕ) (p : Fin m → k) (a : kˣ) :
    cycleTrace χ m p a =
      (χ.character (parameterUnit k) : ℂ) ^ (m+1) /
        (χ.character (polynomialUnit (cycleEquiv k m (p,a)).val) : ℂ) := by
  rw [cycleTrace, polynomialUnit_cycleEquiv, map_div, Units.val_div_eq_div_val,
    div_eq_mul_inv, inv_div, div_eq_mul_inv, mul_assoc]

/-- Recover the same trace directly from the irreducible factors of the cycle. -/
theorem cycleTrace_eq_criticalProduct (χ : LocalQuasiCharData k⸨X⸩) (m : ℕ)
    (p : Fin m → k) (a : kˣ) :
    cycleTrace χ m p a =
      (criticalProduct χ.character.toMonoidHom (cycleEquiv k m (p,a)).val : ℂ) := by
  let Q := cycleEquiv k m (p,a)
  have h1 : Units.mk0 Q.val.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr Q.property.1.ne_zero)
      = 1 := Units.ext Q.property.1.leadingCoeff
  rw [cycleTrace_eq, criticalProduct_eq _ _ Q.property.1.ne_zero, h1, Q.property.2.1,
    map_one, one_mul, map_pow, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  rfl

end
end GL3LLC.Fourier
