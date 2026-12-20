import GL3LLC.WittGhost
import GL3LLC.FourierRegularShift

/-!
# Specialization of logarithmic residues

Compute the ghost residue before specializing the affine parameter.
The Teichmüller lift of a relative unit is itself invertible, so the
logarithmic derivative can be formed over the Witt ring of the whole
parameter line. The length-one computation gives an ordinary polynomial.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields

namespace GL3LLC.Fourier

open ResidualCharThree CubicResidueData HahnSeries

noncomputable section

section Lift

variable {R S : Type} [CommRing R] [CommRing S]

/-- Coefficientwise Teichmüller lift over a base ring. -/
def relativeLift (x : R⸨X⸩) : (WittVector 3 R)⸨X⸩ :=
  x.map (⟨WittVector.teichmuller 3, WittVector.teichmuller_zero 3⟩ : ZeroHom R (WittVector 3 R))

theorem relativeLift_coeff (x : R⸨X⸩) (i : ℤ) :
    (relativeLift x).coeff i = WittVector.teichmuller 3 (x.coeff i) := rfl

theorem relativeLift_map (f : R →+* S) (x : R⸨X⸩) :
    WittLift.map (WittVector.map f) (relativeLift x) = relativeLift (WittLift.map f x) := by
  ext1
  funext i
  exact WittVector.map_teichmuller 3 f (x.coeff i)

theorem relativeLift_red {L : Type} [Field L] (f : R →+* L) (x : R⸨X⸩) :
    WittLift.red L (WittLift.map (WittVector.map f) (relativeLift x)) = WittLift.map f x := by
  rw [relativeLift_map]
  exact WittLift.red_lift _

theorem relativeLift_order (x : R⸨X⸩) : (relativeLift x).order = x.order := by
  have hz (i : ℤ) : (relativeLift x).coeff i = 0 ↔ x.coeff i = 0 := by
    rw [relativeLift_coeff]
    constructor
    · intro h
      simpa using congrArg (fun z : WittVector 3 R => z.coeff 0) h
    · intro h
      rw [h, WittVector.teichmuller_zero]
  by_cases hx : x = 0
  · have he : relativeLift x = 0 := by
      ext1
      funext i
      rw [coeff_zero, hz, hx, coeff_zero]
    rw [he, hx, order_zero, order_zero]
  have hne := (hz _).not.mpr (coeff_order_eq_zero.not.mpr hx)
  have hr : relativeLift x ≠ 0 := fun he => hne (by rw [he, coeff_zero])
  exact le_antisymm (order_le_of_coeff_ne_zero hne)
    (order_le_of_coeff_ne_zero ((hz _).not.mp (coeff_order_eq_zero.not.mpr hr)))

theorem relativeLift_unit [IsDomain R] [CharP R 3] (x : R⸨X⸩ˣ) :
    IsUnit (relativeLift (x : R⸨X⸩)) := by
  rw [isUnit_iff_coeff_order, relativeLift_order, relativeLift_coeff]
  exact ((isUnit_iff_coeff_order _).mp x.isUnit).map (WittVector.teichmuller 3)

/-- The integral ghost sum commutes with arbitrary changes of coefficients. -/
theorem ghost_map {n : ℕ} (f : R →+* S) (A : Fin (n+1) → R⸨X⸩) :
    WittLift.map f (WittLift.ghost A) = WittLift.ghost (fun i => WittLift.map f (A i)) := by
  simp only [WittLift.ghost, map_sum, map_mul, map_pow, map_ofNat]

end Lift

variable {k : Type} [Field k] [CharP k 3] {n : ℕ}

/-- A single Witt vector over the affine line gives the ghost residues in
all fibers, with compatible lifts of the argument and its inverse. -/
theorem relative_ghost (a : TruncatedWittVector 3 (n+1) k[X]⸨X⸩) (G : k[X]⸨X⸩ˣ) :
    ∃ w : WittVector 3 k[X], ∀ (L : Type) [Field L] [Finite L] [CharP L 3]
      (y : k[X] →+* L), ∃ (A : Fin (n+1) → (WittVector 3 L)⸨X⸩)
        (X Y : (WittVector 3 L)⸨X⸩),
      (∀ i, WittLift.red L (A i) = (WittPolar.mapW _ (WittLift.map y) a).coeff i) ∧
      WittLift.red L X = (specializeUnit y G : L⸨X⸩) ∧ X*Y = 1 ∧
      (WittLift.ghost A * WittLift.derivation (WittVector 3 L) X * Y).coeff (-1) =
        WittVector.map y w := by
  let B (i : Fin (n+1)) := relativeLift (a.coeff i)
  let P := relativeLift (G : k[X]⸨X⸩)
  obtain ⟨Q, hQ⟩ := (relativeLift_unit G).exists_right_inv
  change P * Q = 1 at hQ
  refine ⟨(WittLift.ghost B * WittLift.derivation (WittVector 3 k[X]) P * Q).coeff (-1), ?_⟩
  intro L _ _ _ y
  let f := WittLift.map (WittVector.map (p := 3) y)
  refine ⟨fun i => f (B i), f P, f Q, fun i => relativeLift_red y (a.coeff i),
    relativeLift_red y (G : k[X]⸨X⸩), by rw [← map_mul, hQ, map_one], ?_⟩
  rw [← WittLift.map_coeff, map_mul, map_mul, ghost_map, WittLift.map_derivation]

omit [CharP k 3] in
/-- The length-one exponent is a polynomial in the affine parameter. -/
theorem relative_as (R : k[X]⸨X⸩) (G : k[X]⸨X⸩ˣ) :
    ∃ P : k[X], ∀ (L : Type) [Field L] [Finite L] [CharP L 3] (y : k[X] →+* L),
      asChar L (WittLift.map y R) (specializeUnit y G) =
        absoluteTraceAddCharThreeUnits L standardPsi0 (y P) := by
  refine ⟨(R * LaurentSeries.derivative k[X] (G : k[X]⸨X⸩) *
    ((G⁻¹ : k[X]⸨X⸩ˣ) : k[X]⸨X⸩)).coeff (-1), ?_⟩
  intro L _ _ _ y
  rw [asChar_residue, ← WittLift.map_coeff, map_mul, map_mul, WittLift.map_derivative,
    ← specializeUnit_val, ← specializeUnit_val, map_inv, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  rfl

end
end GL3LLC.Fourier
