import GL3LLC.FourierCriticalProduct
import GL3LLC.FourierEvaluation

/-!
# Rank-one characters on the twice punctured projective line

Use the idèle description in the coordinate u. Away from zero and
infinity retain only valuations, and at infinity retain the order
and angular component in 1/u. The principal relations for nonzero
polynomials generate those for rational functions by taking quotients.
A character at zero determines all the zero-cycle traces. In
particular the class of u+1 evaluates a tame character on u.
-/

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

noncomputable section

variable {k : Type} [Field k] [Finite k]

/-- Product of closed-point values for the divisor on the torus. -/
def cycleProduct (b : k[X] → ℂˣ) (H : k[X]) :=
  ∏ P ∈ criticalFactors H, b P ^ criticalMultiplicity H P

/-- Idèle characters unramified on the torus and tame at infinity.
The order of H(u) at infinity is −deg H. Its unit component there
reduces to the leading coefficient. -/
structure RayLine (k : Type) [Field k] [Finite k] where
  origin : ContinuousQuasiChar k⸨X⸩
  scalar : ℂˣ
  angular : kˣ →* ℂˣ
  point : k[X] → ℂˣ
  principal : ∀ (H : k[X]) (hH : H ≠ 0),
    origin (polynomialUnit H) *
      angular (Units.mk0 H.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hH)) *
      cycleProduct point H = scalar ^ H.natDegree

namespace RayLine

def extend (χ : ContinuousQuasiChar k⸨X⸩) : RayLine k where
  origin := χ
  scalar := χ (parameterUnit k)
  angular := (χ.toMonoidHom.comp (constantUnit k))⁻¹
  point := fun P => χ (parameterUnit k) ^ P.natDegree / χ (polynomialUnit P)
  principal := by
    intro H hH
    let a := Units.mk0 H.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hH)
    change χ (polynomialUnit H) * (χ (constantUnit k a))⁻¹ *
      criticalProduct χ.toMonoidHom H = _
    rw [criticalProduct_eq _ H hH,map_mul,map_pow]
    change χ (polynomialUnit H) * (χ (constantUnit k a))⁻¹ *
      (χ (constantUnit k a) * χ (parameterUnit k) ^ H.natDegree / χ (polynomialUnit H)) = _
    rw [← mul_div_assoc,← mul_assoc,inv_mul_cancel_right,mul_div_cancel_left]

variable (L : RayLine k)

def trace (H : k[X]) := cycleProduct L.point H

theorem monic_trace (H : k[X]) (hm : H.Monic) :
    L.trace H = L.scalar ^ H.natDegree / L.origin (polynomialUnit H) := by
  have h := L.principal H hm.ne_zero
  rw [show Units.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr hm.ne_zero) = (1 : kˣ) from
    Units.ext hm.leadingCoeff, map_one, mul_one] at h
  exact (eq_div_iff_mul_eq'.mpr ((mul_comm _ _).trans h))

theorem scalar_eq : L.scalar = L.origin (parameterUnit k) := by
  have h := L.monic_trace Polynomial.X Polynomial.monic_X
  have h0 : criticalFactors (Polynomial.X : k[X]) = ∅ := by
    ext P
    simp only [mem_criticalFactors_iff Polynomial.X_ne_zero,Finset.notMem_empty,iff_false]
    rintro ⟨hm,hi,hd,hn⟩
    exact hn ((Polynomial.eq_of_monic_of_associated hm Polynomial.monic_X)
      (hi.associated_of_dvd Polynomial.irreducible_X hd))
  rw [trace,cycleProduct,h0,Finset.prod_empty,Polynomial.natDegree_X,pow_one,polynomialUnit_X] at h
  exact div_eq_one.mp h.symm

theorem cycle_formula (H : k[X]) (hm : H.Monic) :
    L.trace H = L.origin (parameterUnit k) ^ H.natDegree / L.origin (polynomialUnit H) := by
  rw [monic_trace L _ hm,L.scalar_eq]

theorem parameter_plus_one :
    polynomialUnit (Polynomial.X + 1 : k[X]) ∈ unitFiltration k⸨X⸩ 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl,mem_unitFiltration_succ_iff_sub_mem_lattice,mem_lattice,
    polynomialUnit_val _ (show (Polynomial.X + 1 : k[X]) ≠ 0 by
      simpa using (Polynomial.monic_X_add_C (1 : k)).ne_zero),map_add,map_one,add_sub_cancel_right]
  rw [← polynomialUnit_val _ Polynomial.X_ne_zero,polynomialUnit_X,parameterUnit_ord]
  simp

theorem minus_one (ht : QuasiCharTrivialOnUnitFiltration k⸨X⸩ L.origin 1) :
    L.trace (Polynomial.X + 1) = L.origin (parameterUnit k) := by
  have hm : (Polynomial.X + 1 : k[X]).Monic := by simpa using Polynomial.monic_X_add_C (1 : k)
  have hd : (Polynomial.X + 1 : k[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_add_C (1 : k)
  rw [L.cycle_formula _ hm,hd,ht _ parameter_plus_one,div_one,pow_one]

end RayLine
end
end GL3LLC.Fourier
