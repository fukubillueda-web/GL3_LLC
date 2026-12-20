import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Transport of an alternating pairing on the leading plane

A multiplicative alternating pairing on a two-dimensional prime-field
vector space is determined by its value on one ordered basis. A linear
action of determinant one therefore fixes the pairing.
-/

namespace GL3LLC.BoundaryPairingTransport

open Multiplicative

variable {X W Y : Type} [CommGroup X] [AddCommGroup W] [Module (ZMod 3) W]
  [CommGroup Y]

variable (hdim : Module.finrank (ZMod 3) W = 2)
  (e : X ≃* Multiplicative W) (B : X →* X →* Y) (halt : ∀ x, B x x = 1)

private def pull (v w : W) : Y := B (e.symm (ofAdd v)) (e.symm (ofAdd w))

private theorem scalar (a : ZMod 3) (v : W) :
    e.symm (ofAdd (a • v)) = e.symm (ofAdd v) ^ a.val := by
  rw [← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]

private theorem move_scalar (a c : ZMod 3) (v w : W) :
    pull e B (a • v) (c • w) = pull e B v ((a*c) • w) := by
  rw [mul_smul, pull, pull, scalar e a, scalar e a, map_pow, MonoidHom.pow_apply, map_pow]

include halt

omit [Module (ZMod 3) W] in
private theorem skew (v w : W) : pull e B v w = (pull e B w v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h := halt (e.symm (ofAdd (v+w)))
  simpa only [pull, ofAdd_add, map_mul, MonoidHom.mul_apply, halt, one_mul, mul_one] using h

private theorem expansion (a b c d : ZMod 3) (v w : W) :
    pull e B (a • v + b • w) (c • v + d • w) =
      pull e B v ((a*d-c*b) • w) := by
  have hdiag (p q : ZMod 3) (x : W) : pull e B (p • x) (q • x) = 1 := by
    rw [move_scalar, pull, scalar, map_pow, halt, one_pow]
  have hsum (u v x y : W) :
      pull e B (u+v) (x+y) =
        (pull e B u x * pull e B u y) * (pull e B v x * pull e B v y) := by
    simp only [pull, ofAdd_add, map_mul, MonoidHom.mul_apply]
    exact mul_mul_mul_comm _ _ _ _
  rw [hsum, hdiag, hdiag, one_mul, mul_one, skew e B halt (b • w) (c • v),
    move_scalar, move_scalar, sub_smul]
  simp only [pull, ofAdd_sub, map_div]
  rw [div_eq_mul_inv]

/-- The commutator pairing in any ordered basis depends only on the
determinant of the two input columns. -/
theorem determinant_formula (b : Module.Basis (Fin 2) (ZMod 3) W) (v : Fin 2 → W) :
    B (e.symm (ofAdd (v 0))) (e.symm (ofAdd (v 1))) =
      B (e.symm (ofAdd (b 0))) (e.symm (ofAdd (b 1))) ^ (b.det v).val := by
  have h (x : W) : b.repr x 0 • b 0 + b.repr x 1 • b 1 = x := by
    simpa only [Fin.sum_univ_two] using b.sum_repr x
  have heq := expansion e B halt (b.repr (v 0) 0) (b.repr (v 0) 1)
    (b.repr (v 1) 0) (b.repr (v 1) 1) (b 0) (b 1)
  rw [h, h, pull, pull, scalar, map_pow] at heq
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  exact heq

variable [FiniteDimensional (ZMod 3) W]

include hdim in
/-- Every determinant-one action on the leading plane preserves every
alternating bicharacter, including the commutator pairing on self-twists. -/
theorem invariant (f : X ≃* X) (L : Module.End (ZMod 3) W)
    (hdet : LinearMap.det L = 1) (hact : ∀ x, (e (f x)).toAdd = L (e x).toAdd)
    (x y : X) : B (f x) (f y) = B x y := by
  let b := Module.finBasisOfFinrankEq (ZMod 3) W hdim
  let v : Fin 2 → W := ![(e x).toAdd, (e y).toAdd]
  have hf := determinant_formula e B halt b (L ∘ v)
  rw [Module.Basis.det_comp, hdet, one_mul, ← determinant_formula e B halt b v] at hf
  simpa only [v, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← hact, ofAdd_toAdd, MulEquiv.symm_apply_apply] using hf

end GL3LLC.BoundaryPairingTransport
