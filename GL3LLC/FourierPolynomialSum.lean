import GL3LLC.FourierNewton
import LanglandsFirstMainLemma.FiniteField.QuadraticPhase

/-!
# Separation of the polynomial phase at minus one

The coefficient tuple splits into its first d entries, the leading
unit, and N reversed and normalized entries. This separates the
Newton polynomial from the linear phase in a single change of
variables, including the case d = 0.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.FourierNewton

noncomputable section

variable {k : Type} [Field k]

/-- Coefficients indexed from degree zero, with constant term one,
intermediate tuple p, and leading coefficient a at degree m+1. -/
def coeffs (m : ℕ) (p : Fin m → k) (a : kˣ) : ℕ → k
  | 0 => 1
  | i + 1 => if h : i < m then p ⟨i, h⟩ else if i = m then (a : k) else 0

@[simp] theorem coeffs_zero (m : ℕ) (p : Fin m → k) (a : kˣ) :
    coeffs m p a 0 = 1 := rfl

@[simp] theorem coeffs_top (m : ℕ) (p : Fin m → k) (a : kˣ) :
    coeffs m p a (m+1) = (a : k) := by simp [coeffs]

@[simp] theorem coeffs_entry (m : ℕ) (p : Fin m → k) (a : kˣ) (i : Fin m) :
    coeffs m p a (i.val+1) = p i := by simp [coeffs, i.isLt]

theorem coeffs_above (m : ℕ) (p : Fin m → k) (a : kˣ) {j : ℕ} (hj : m+1 < j) :
    coeffs m p a j = 0 := by
  cases j with
  | zero => omega
  | succ j => simp [coeffs, show ¬ j < m by omega, show j ≠ m by omega]

/-- The first d intermediate coefficients. -/
def initial (d N : ℕ) (p : Fin (d+N) → k) : Fin d → k := p ∘ Fin.castAdd N

/-- The normalized coefficients read from the high-degree end. -/
def normalized (m : ℕ) (p : Fin m → k) (a : kˣ) (j : ℕ) : k :=
  coeffs m p a (m + 1 - j) / (a : k)

theorem coeffs_initial (d N : ℕ) (p : Fin (d+N) → k) (a b : kˣ) (j : ℕ) (hj : j ≤ d) :
    coeffs (d+N) p a j = coeffs d (initial d N p) b j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [coeffs, coeffs, dif_pos (show j < d+N by omega), dif_pos (show j < d by omega)]
    rfl

/-- Append the high coefficients in reverse order, scaled by the
leading unit so that their normalized values are z. -/
def assemble (d N : ℕ) (p : Fin d → k) (z : Fin N → k) (a : kˣ) : Fin (d+N) → k :=
  Fin.append p (fun i => (a : k) * z i.rev)

@[simp] theorem initial_assemble (d N : ℕ) (p : Fin d → k) (z : Fin N → k) (a : kˣ) :
    initial d N (assemble d N p z a) = p := by
  funext i
  simp only [initial, Function.comp_apply, assemble, Fin.append_left]

theorem normalized_assemble (d N : ℕ) (p : Fin d → k) (z : Fin N → k) (a : kˣ)
    (i : Fin N) : normalized (d+N) (assemble d N p z a) a (i.val+1) = z i := by
  rw [normalized,
    show d + N + 1 - (i.val + 1) = (Fin.natAdd d i.rev).val + 1 by
      rw [Fin.val_natAdd, Fin.val_rev]
      omega,
    coeffs_entry, assemble, Fin.append_right, Fin.rev_rev, mul_div_cancel_left₀ _ a.ne_zero]

/-- The free normalized coefficients, together with the lower tuple
and the rescaled leading unit, parametrize all coefficient tuples. -/
def coefficientEquiv (d N : ℕ) (b : kˣ) :
    ((Fin N → k) × ((Fin d → k) × kˣ)) ≃ ((Fin (d+N) → k) × kˣ) where
  toFun w := (assemble d N w.2.1 w.1 (b * w.2.2), b * w.2.2)
  invFun w := (fun i => normalized (d+N) w.1 w.2 (i.val+1), initial d N w.1, b⁻¹ * w.2)
  left_inv := by
    rintro ⟨z, p, a⟩
    simp only [normalized_assemble, initial_assemble, inv_mul_cancel_left]
  right_inv := by
    rintro ⟨p, a⟩
    simp only [mul_inv_cancel_left]
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [assemble, Fin.append_left, initial, Function.comp_apply]
    simp only [assemble, Fin.append_right, normalized]
    rw [show d + N + 1 - (j.rev.val + 1) = (Fin.natAdd d j).val + 1 by
          rw [Fin.val_natAdd, Fin.val_rev]
          omega,
        coeffs_entry, mul_div_cancel₀ _ a.ne_zero]

/-- The Newton phase after the common coefficient has been set to zero. -/
def truncatedPhase (N : ℕ) (f : ℕ → k) (z : Fin N → k) : k :=
  phase f (Function.update (coeffs N z 1) (N+1) 0) (N+1)

theorem truncatedPhase_eq (N : ℕ) (f : ℕ → k) (z : Fin N → k) :
    truncatedPhase N f z = phase f (coeffs N z 1) N +
      f (N+1) * s (Function.update (coeffs N z 1) (N+1) 0) (N+1) := by
  rw [truncatedPhase, phase_succ]
  congr 1
  exact phase_congr f N fun i _ hi =>
    Function.update_of_ne (show i ≠ N+1 by omega) _ _

theorem neg_phase_assemble (d N : ℕ) (f : ℕ → k) (b : kˣ)
    (hb : (b : k) = ((N+1 : ℕ) : k) * f (N+1))
    (p : Fin d → k) (z : Fin N → k) (a : kˣ) :
    -phase f (normalized (d+N) (assemble d N p z (b*a)) (b*a)) (N+1) =
      -truncatedPhase N f z + coeffs d p a d / (a : k) := by
  let w := assemble d N p z (b*a)
  let v := normalized (d+N) w (b*a)
  have ht : phase f (Function.update v (N+1) 0) (N+1) = truncatedPhase N f z := by
    apply phase_truncated_congr
    intro i hi hi'
    cases i with
    | zero => omega
    | succ i =>
      let j : Fin N := ⟨i, by omega⟩
      exact (normalized_assemble d N p z (b*a) j).trans (coeffs_entry N z 1 j).symm
  have hlast : (b : k) * v (N+1) = coeffs d p a d / (a : k) := by
    change (b : k) * (coeffs (d+N) w (b*a) (d+N+1-(N+1)) / ((b*a : kˣ) : k)) = _
    rw [show d+N+1-(N+1) = d by omega, coeffs_initial d N w (b*a) a d le_rfl,
      show initial d N w = p from initial_assemble d N p z _, Units.val_mul, ← mul_div_assoc,
      mul_div_mul_left _ _ b.ne_zero]
  change -phase f v (N+1) = _
  rw [phase_last, ht, ← hb, hlast, neg_sub, sub_eq_neg_add]

variable [Fintype k]

/-- The common finite-field factor at y = -1. -/
def G (N : ℕ) (f : ℕ → k) (Ψ : FiniteAddChar k) : ℂ :=
  ∑ z : Fin N → k, Ψ (-truncatedPhase N f z)

@[simp] theorem G_zero (f : ℕ → k) (Ψ : FiniteAddChar k) : G 0 f Ψ = 1 := by
  rw [G, Fintype.sum_unique, truncatedPhase, phase_succ, s_succ _ 0]
  simp [phase]

variable [DecidableEq k]

/-- The sum over intermediate coefficients and the leading unit. -/
def polynomialSum (d N : ℕ) (f : ℕ → k) (A : (Fin d → k) → ℂ)
    (η : kˣ →* ℂˣ) (Ψ : FiniteAddChar k) : ℂ :=
  ∑ w : (Fin (d+N) → k) × kˣ,
    A (initial d N w.1) * (η w.2 : ℂ) * Ψ (-phase f (normalized (d+N) w.1 w.2) (N+1))

/-- The same sum for the phase t. At d = 0 the numerator in the
argument of Ψ is the constant coefficient one. -/
def linearSum (d : ℕ) (A : (Fin d → k) → ℂ) (η : kˣ →* ℂˣ) (Ψ : FiniteAddChar k) : ℂ :=
  ∑ w : (Fin d → k) × kˣ,
    A w.1 * (η w.2 : ℂ) * Ψ (coeffs d w.1 w.2 d / (w.2 : k))

/-- Separation of the finite-field factor from the linear-phase sum.
The argument works without any restriction on the lower weight A. -/
theorem polynomial_sum (d N : ℕ) (f : ℕ → k) (A : (Fin d → k) → ℂ)
    (η : kˣ →* ℂˣ) (Ψ : FiniteAddChar k) (b : kˣ)
    (hb : (b : k) = ((N+1 : ℕ) : k) * f (N+1)) :
    polynomialSum d N f A η Ψ = (η b : ℂ) * G N f Ψ * linearSum d A η Ψ := by
  rw [polynomialSum, ← (coefficientEquiv d N b).sum_comp, Fintype.sum_prod_type,
    G, Finset.mul_sum, linearSum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  rintro ⟨p, a⟩ _
  simp only [coefficientEquiv, Equiv.coe_fn_mk, initial_assemble]
  rw [neg_phase_assemble d N f b hb, AddChar.map_add_eq_mul, map_mul, Units.val_mul]
  ring

theorem polynomial_sum_linear (d : ℕ) (f : ℕ → k) (hf : f 1 = 1)
    (A : (Fin d → k) → ℂ) (η : kˣ →* ℂˣ) (Ψ : FiniteAddChar k) :
    polynomialSum d 0 f A η Ψ = linearSum d A η Ψ := by
  rw [polynomial_sum d 0 f A η Ψ 1 (by simp [hf]), G_zero, map_one]
  simp

theorem linearSum_zero (A : (Fin 0 → k) → ℂ) (η : kˣ →* ℂˣ) (Ψ : FiniteAddChar k) :
    linearSum 0 A η Ψ = A default * ∑ a : kˣ, (η a : ℂ) * Ψ ((a : k)⁻¹) := by
  rw [linearSum, Fintype.sum_prod_type, Fintype.sum_unique, Finset.mul_sum]
  simp [mul_assoc]

/-- Reindexing by inversion gives the usual Gauss sum in the tame case. -/
theorem linearSum_zero_inv (A : (Fin 0 → k) → ℂ) (η : kˣ →* ℂˣ) (Ψ : FiniteAddChar k) :
    linearSum 0 A η Ψ = A default * ∑ a : kˣ, (η a : ℂ)⁻¹ * Ψ (a : k) := by
  rw [linearSum_zero, ← Equiv.sum_comp (Equiv.inv kˣ)
    (fun a => (η a : ℂ) * Ψ ((a : k)⁻¹))]
  simp [Units.val_inv_eq_inv_val]

end

end GL3LLC.FourierNewton
