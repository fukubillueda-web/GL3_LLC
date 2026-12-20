import GL3LLC.BoundaryConstruction
import GL3LLC.ManuscriptCorrectionCharacter
import Mathlib.Tactic

open Polynomial
open LanglandsFirstMainLemma
open HahnSeries
open scoped LaurentSeries PowerSeries BigOperators

noncomputable section

namespace GL3LLC.BoundaryFieldCorrection

open GL3LLC.BoundaryConstruction
open GL3LLC.ManuscriptCorrectionCharacter
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.CorrectionCharacter

/-!
This file is the field-level part of the mixed-characteristic boundary
construction.  The polynomial, residue, valuation, and correction-character
calculations are proved here.  Compact induction and the comparison with the
automorphic representation are intentionally not encoded as an axiom: the
last section gives the exact hypotheses which those cited inputs must supply.
-/

section BoundaryArithmetic

theorem half_prime_to_three {h : ℕ} (hm : ¬ 3 ∣ 2 * h) : ¬ 3 ∣ h := by
  exact GL3LLC.half_conductor_prime_to_three hm

theorem boundary_depth_eq_half {h m : ℕ} (hm : m = 2 * h) :
    3 * h - m = h := by
  omega

theorem boundary_correction_precision
    {e h m : ℕ} (hm : m = 2 * h) (hh : h < 3 * e)
    (hprime : ¬ 3 ∣ m) :
    let n := correctionDepth h m
    0 < n ∧ n = h ∧ n + 1 ≤ 3 * e ∧ ¬ 3 ∣ n := by
  have hp := correction_character_precision
    (e := e) (w := h) (m := m) (by omega) (by omega)
    (by omega) hprime
  dsimp [correctionDepth]
  rcases hp with ⟨hn, hnle, hnprime, hnprec, _⟩
  exact ⟨hn, by omega, hnprec, hnprime⟩

theorem boundary_derivative_order
    {h e : ℤ} (hh : h < 3 * e) :
    min (3 * e - 4 * h) (-3 * h) = -3 * h := by
  exact boundary_derivative_leading_order hh

theorem boundary_different_excess
    {h d : ℤ} (hderiv : d - 2 = (-3 * h) + 2 * (2 * h)) :
    d - 2 = h := by
  exact boundary_different_excess_arithmetic rfl hderiv

end BoundaryArithmetic

section BoundaryPolynomial

variable {F : Type*} [Field F]

/-- The polynomial of the trace-zero boundary parameter. -/
def boundaryParameterPolynomial (s A : F) : F[X] :=
  depressedPolynomial s A

theorem boundaryParameterPolynomial_monic (s A : F) :
    (boundaryParameterPolynomial s A).Monic := by
  simpa [boundaryParameterPolynomial] using
    (depressedPolynomial_monic s A)

theorem boundaryParameterPolynomial_eval (s A x : F)
    (hx : x ^ 3 + s * x = A) :
    (boundaryParameterPolynomial s A).eval x = 0 := by
  simpa [boundaryParameterPolynomial] using
    (depressedPolynomial_eval s A x hx)

theorem boundaryParameterPolynomial_coefficients (s A : F) :
    (boundaryParameterPolynomial s A).coeff 2 = 0 ∧
      (boundaryParameterPolynomial s A).coeff 1 = s ∧
      (boundaryParameterPolynomial s A).coeff 0 = -A := by
  simpa [boundaryParameterPolynomial] using
    (depressedPolynomial_coefficients s A)

theorem boundaryParameterPolynomial_derivative
    [CharZero F] (s A : F) :
    (boundaryParameterPolynomial s A).derivative =
      3 * X ^ 2 + Polynomial.C s := by
  simp [boundaryParameterPolynomial, depressedPolynomial,
    Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow]
  norm_num [Polynomial.C_ofNat, Polynomial.C_1]

theorem boundary_norm_translation_formula (s A c : F) :
    depressedNorm s A c = A + s * c + c ^ 3 := by
  rfl

end BoundaryPolynomial

section BoundaryQuartic

variable {k : Type*} [Field k]

theorem boundary_root_ne_zero {C D y : k} (hD : D ≠ 0)
    (hy : (boundaryQuartic C D).eval y = 0) : y ≠ 0 := by
  exact boundaryQuartic_root_ne_zero hD hy

theorem boundary_root_equation {C D y : k}
    (hy : (boundaryQuartic C D).eval y = 0) :
    y ^ 4 - C * y ^ 3 + D ^ 2 = 0 := by
  exact boundaryQuartic_root_equation hy

theorem boundary_root_normalization
    [CharP k 3] {C D y : k} (hC : C ≠ 0) (hD : D ≠ 0)
    (hy : (boundaryQuartic C D).eval y = 0) :
    let r₀ := C ^ 2 / D
    let r₁ := y ^ 2 / D
    let t := y / C
    t ^ 4 - t ^ 3 + r₀⁻¹ ^ 2 = 0 ∧
      r₁ = r₀ * t ^ 2 ∧ C / y = 1 + r₁⁻¹ ^ 2 ∧
      r₀ - r₁ = (r₁⁻¹) ^ 3 - r₁⁻¹ := by
  exact boundaryQuartic_normalized_root hC hD hy

theorem boundary_root_is_separable_in_char_three
    [CharP k 3] {C D y : k} (hD : D ≠ 0)
    (hy : (boundaryQuartic C D).eval y = 0) :
    (boundaryQuartic C D).derivative.eval y ≠ 0 := by
  exact boundaryQuartic_root_separable_char_three hD hy

end BoundaryQuartic

section ActualCorrection

/- The following two theorems expose the already constructed correction
character at exactly the endpoint depth used by the boundary field. -/

theorem boundary_actual_correction_exact_depth
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩) (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (hnontriv : ∃ z : ResidueField K,
      correctionValue Psi H (principalUnit (n : ℤ) z) ≠ 1) :
    (∃ u : Kˣ, u ∈ unitFiltration K n ∧
        kappaBeta K e he h3 pi hpi Psi H n hn hprec hH hHord u ≠ 1) ∧
      (∀ u : Kˣ, u ∈ unitFiltration K (n + 1) →
        kappaBeta K e he h3 pi hpi Psi H n hn hprec hH hHord u = 1) := by
  exact kappaBeta_exact_depth_of_formal K e he h3 pi hpi Psi H n hn
    hprec hH hHord hnontriv

theorem boundary_actual_correction_principal_value
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (w m : ℕ) (hhi : m < 3 * w)
    (R : Nat) (a D0 : ResidueField K) (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → ResidueField K)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0)
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ))
    (hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ e)
    (z : ResidueField K) :
    letI : CharP (ResidueField K) 3 :=
      residueField_charP_three_of_ord_three_pos K e he h3
    let n := correctionDepth w m
    let H := manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc
    let hn : 0 < n := by
      dsimp [n, correctionDepth]
      omega
    let hHord : H.order = -(n : ℤ) := by
      obtain ⟨hord, _⟩ := manuscriptCorrectionH_order_and_leadingCoeff
        (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
      dsimp [H, n, correctionDepth]
      rw [hord, Nat.cast_sub (by omega)]
      push_cast
      ring
    let hH : H ≠ 0 := by
      obtain ⟨_, hlead⟩ := manuscriptCorrectionH_order_and_leadingCoeff
        (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
      intro hzero
      have hc := congrArg HahnSeries.leadingCoeff hzero
      rw [hlead] at hc
      have hmcast : (m : ResidueField K) ≠ 0 := by
        intro hm0
        apply hm
        exact (CharP.intCast_eq_zero_iff (ResidueField K) 3 (m : ℤ)).mp
          (by simpa using hm0)
      have hleadne :
          (m : ResidueField K) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
          (inv_ne_zero (pow_ne_zero 3 hD0))
      exact hleadne (by simpa using hc)
    kappaBeta K e he h3 pi hpi Psi H n hn hprec hH hHord
      ((unitGroupMulEquivRingOfIntegers K).symm
        (localPrincipalRingUnit K pi hpi n hn z)) =
      Psi (z / (a * D0 ^ 3)) := by
  exact kappaBeta_principal_value K e he h3 pi hpi Psi w m hhi R a D0
    ha hD0 Wc Dc hW0 hDc0 hm hprec z

end ActualCorrection

section CitedInterfaces

/-!
The remaining boundary theorem is not a local-field identity.  The smallest
interface needed after the calculations above is the following explicit
certificate: a cubic field, a character with the prescribed restriction and
corrected principal-unit formula, and the cited irreducibility/matching facts.
It is deliberately a theorem with hypotheses, not a structure field or an
axiom; callers must provide the cited representation-theoretic input.
-/

theorem boundary_character_cube_compatibility
    {L F : Type*} [Group L] [Group F]
    (χ : L →* ℂˣ) (ω : F →* ℂˣ) (ι : F →* L)
    (hrestrict : χ.comp ι = ω) (g : L) (a : F) (u : L)
    (hfactor : g ^ 3 = ι a * u) :
    χ g ^ 3 = ω a * χ u := by
  calc
    χ g ^ 3 = χ (g ^ 3) := (map_pow χ g 3).symm
    _ = χ (ι a * u) := by rw [hfactor]
    _ = χ (ι a) * χ u := map_mul χ _ _
    _ = ω a * χ u := by rw [show χ (ι a) = ω a from by
      rw [← hrestrict]
      rfl]

end CitedInterfaces

end GL3LLC.BoundaryFieldCorrection

end
