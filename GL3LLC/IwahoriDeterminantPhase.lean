import GL3LLC.Section17IwahoriPowers
import GL3LLC.CubicWeilComparison
import GL3LLC.IwahoriTraceDual

/-!
# The determinant phase on Iwahori layers

For the test function and the even core range of
`thm:general-automorphic-factors`, the nonlinear determinant terms lie
at or beyond the conductor of the twisting character. Comparing with
the principal unit of the trace gives the required additive phase.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriDeterminantPhase

open Section17IwahoriPowers Section17DeterminantDepth CubicStationaryArithmetic

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Each principal minor has depth at least the ceiling of `2r/3`.
The two offsets in every off-diagonal product cancel. -/
theorem secondCoefficient_mem {r : ℤ} {X : Matrix (Fin 3) (Fin 3) F}
    (hX : InIwahoriPower F r X) :
    secondCoefficient X ∈ lattice F ((2 * r + 2) / 3) := by
  have hminor (i j : Fin 3) :
      X i i * X j j - X i j * X j i ∈ lattice F ((2 * r + 2) / 3) := by
    apply sub_mem_lattice F
    · exact lattice_antitone F (show (2 * r + 2) / 3 ≤ entryDepth r i i + entryDepth r j j by
        unfold entryDepth
        omega) (mul_mem_lattice F (hX i i) (hX j j))
    · exact lattice_antitone F (show (2 * r + 2) / 3 ≤ entryDepth r i j + entryDepth r j i by
        unfold entryDepth
        omega) (mul_mem_lattice F (hX i j) (hX j i))
  exact add_mem_lattice F (add_mem_lattice F (hminor 0 1) (hminor 0 2)) (hminor 1 2)

/-- The same bound holds for the full error after the linear term. -/
theorem nonlinear_error_mem {r : ℤ} (hr : 0 < r) {X : Matrix (Fin 3) (Fin 3) F}
    (hX : InIwahoriPower F r X) :
    (1 + X).det - (1 + X.trace) ∈ lattice F ((2 * r + 2) / 3) := by
  rw [det_one_add, add_assoc (1 + X.trace), add_sub_cancel_left]
  exact add_mem_lattice F (secondCoefficient_mem F hX)
    (lattice_antitone F (by omega) (det_mem_lattice F hX))

/-- Exactly the ordinary linearizer used by the automorphic calculation. -/
def TwistCoefficient (psi : LocalAddCharData F) (nu : LocalQuasiCharData F) (c : F) : Prop :=
  let d := nu.conductor - 1
  ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) ∧
  ∀ u : Fˣ, u ∈ unitFiltration F (d / 2 + 1) →
    nu.character u = psi.character (c * ((u : F) - 1))

theorem of_linearizes (psi : LocalAddCharData F) (nu : LocalQuasiCharData F)
    (c : F) (h : CubicWeil.Linearizes F psi nu c) :
    TwistCoefficient F psi nu c := ⟨h.1, h.2.2⟩

theorem exists_twistCoefficient (hchar : residueCharacteristic F = 3)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1) (nu : LocalQuasiCharData F) :
    ∃ c, TwistCoefficient F psi nu c := by
  let d := nu.conductor - 1
  obtain ⟨c, hc, hnu⟩ := CubicTwistLinearizer.exists_coefficient F hchar psi hpsi nu d rfl
  refine ⟨c, hc, ?_⟩
  change ∀ u : Fˣ, u ∈ unitFiltration F (d / 2 + 1) →
    nu.character u = psi.character (c * ((u : F) - 1))
  rcases hc with ⟨hd, rfl⟩ | ⟨hd, hord⟩
  · simpa only [hd, Nat.zero_div, zero_mul] using hnu
  · have h2 : ord F (2 : F) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
        (by rw [hchar]; norm_num)
    have horder : ord F c = ((-((nu.conductor : ℤ) + psi.conductor)) : WithTop ℤ) := by
      rw [hord, hpsi]
      norm_cast
      omega
    exact StationaryQuadraticConductor.quadratic_linearization_restrict
      F nu.character psi.character psi.conductor psi.isConductor nu.conductor
      (d / 3 + 1) (d / 2 + 1) (by omega) (by omega) (by omega) c horder h2 hnu

variable (psi : LocalAddCharData F) (nu : LocalQuasiCharData F) (c : F)

/-- Linearization at every layer where the trace is in the ordinary
linearization range and the other two coefficients exceed the Swan depth. -/
theorem det_phase (hlin : TwistCoefficient F psi nu c)
    {r : ℤ} (hr : 0 < r)
    (htr : (((nu.conductor - 1) / 2 + 1 : ℕ) : ℤ) ≤ (r + 2) / 3)
    (hnl : ((nu.conductor - 1 : ℕ) : ℤ) < (2 * r + 2) / 3)
    (X : Matrix (Fin 3) (Fin 3) F) (hX : InIwahoriPower F r X)
    (t : Fˣ) (ht : (t : F) = (1 + X).det) :
    nu.character t = psi.character (c * X.trace) := by
  let j := (nu.conductor - 1) / 2
  have htrace := lattice_antitone F htr (IwahoriTraceDual.trace_mem F hX)
  let u := principalUnitOf F j X.trace htrace
  have hu : u ∈ unitFiltration F (j + 1) := principalUnitOf_mem F j _ _
  have ht0 : t ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero, ht, ord_det_one_add_eq_zero F hr hX]
  have hdiv : t / u ∈ unitFiltration F nu.conductor := by
    apply (div_mem_unitFiltration_iff_congruentAtDepth F _ _ _ ht0
      (unitFiltration_le_unitGroup F _ hu)).mpr
    rw [congruentAtDepth_iff_sub_mem_lattice, ht]
    exact lattice_antitone F (by omega) (nonlinear_error_mem F hr hX)
  have heq := nu.isConductor.trivial _ hdiv
  rw [map_div, div_eq_one] at heq
  rw [heq, hlin.2 u hu]
  change psi.character (c * (1 + X.trace - 1)) = _
  rw [add_sub_cancel_left]

/-- The layer of the test function, with `N = floor(max(m,3d)/2) + 1`. -/
theorem det_phase_N (hlin : TwistCoefficient F psi nu c)
    (m : ℕ) (X : Matrix (Fin 3) (Fin 3) F)
    (hX : InIwahoriPower F ((S m (nu.conductor - 1) / 2 + 1 : ℕ) : ℤ) X)
    (t : Fˣ) (ht : (t : F) = (1 + X).det) :
    nu.character t = psi.character (c * X.trace) := by
  have hS : 3 * (nu.conductor - 1) ≤ S m (nu.conductor - 1) := le_max_right _ _
  exact det_phase F psi nu c hlin (by omega) (by omega) (by omega) X hX t ht

/-- The additional layer in the even core case `m = 2h > 3d`. -/
theorem det_phase_even (hlin : TwistCoefficient F psi nu c)
    (h : ℕ) (hgt : 3 * (nu.conductor - 1) < 2 * h)
    (X : Matrix (Fin 3) (Fin 3) F) (hX : InIwahoriPower F (h : ℤ) X)
    (t : Fˣ) (ht : (t : F) = (1 + X).det) :
    nu.character t = psi.character (c * X.trace) := by
  exact det_phase F psi nu c hlin (by omega) (by omega) (by omega) X hX t ht

end GL3LLC.IwahoriDeterminantPhase
