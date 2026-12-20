import GL3LLC.FourierUnitJets
import GL3LLC.FourierPolynomialSum
import GL3LLC.FourierDt

/-!
# The coefficient sum for a Laurent character

In the zero-cycle coordinates the quotient of the leading coefficient
by the polynomial is the inverse of a unit jet. For conductor d + 1
this identifies the entire linear coefficient sum at y = -1 with
the Gauss sum for dt, without choosing a leading additive character.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open HahnSeries CloseFields FourierNewton

noncomputable section

variable {k : Type} [Field k] [Finite k]

/-- The coefficient embedding into the multiplicative group. -/
def constantUnit (k : Type) [Field k] : kˣ →* k⸨X⸩ˣ :=
  Units.map (HahnSeries.C (Γ := ℤ)).toMonoidHom

omit [Finite k] in
theorem constantUnit_coe (a : kˣ) : (constantUnit k a : k⸨X⸩) = single 0 (a:k) := rfl

theorem jetUnit_div (d : ℕ) (p : Fin d → k) (a : kˣ) :
    (jetUnit d p a).val = (jetUnit d p 1).val / constantUnit k a := by
  apply Units.ext
  rw [Units.val_div_eq_div_val,jetUnit_val,jetUnit_val,constantUnit_coe,Units.val_one,
    single_zero_one,div_one]

/-- The full polynomial 1 + p₁t + ⋯ + pₘtᵐ + a t^(m+1). -/
def cycleUnit (m : ℕ) (p : Fin m → k) (a : kˣ) : unitFiltration k⸨X⸩ 0 :=
  jetUnit (m+1) (fun i => coeffs m p a (i.val+1)) 1

theorem cycleUnit_coeff (m : ℕ) (p : Fin m → k) (a : kˣ) (j : ℕ) :
    ((cycleUnit m p a).val : k⸨X⸩).coeff j = coeffs m p a j := by
  cases j with
  | zero => simp [cycleUnit, jetUnit_coeff_zero]
  | succ j =>
    by_cases hj : j < m+1
    · have h := jetUnit_coeff_succ (m+1) (fun i => coeffs m p a (i.val+1)) 1 ⟨j,hj⟩
      simpa [cycleUnit] using h
    rw [coeffs_above _ _ _ (by omega),cycleUnit,jetUnit_val,
      Units.val_one,single_zero_one,div_one,coeff_add,coeff_one,if_neg (by omega),
      zero_add,coeff_sum]
    exact Finset.sum_eq_zero (fun i _ => coeff_single_of_ne (by omega))

variable (χ : LocalQuasiCharData k⸨X⸩)

def constantChar : kˣ →* ℂˣ := χ.character.toMonoidHom.comp (constantUnit k)

def weightJet (d : ℕ) (p : Fin d → k) : ℂ :=
  (χ.character (jetUnit d p 1).val : ℂ)⁻¹

theorem jet_character (d : ℕ) (p : Fin d → k) (a : kˣ) :
    (χ.character (jetUnit d p a).val : ℂ)⁻¹ =
      weightJet χ d p * (constantChar χ a : ℂ) := by
  rw [jetUnit_div,map_div,Units.val_div_eq_div_val,inv_div,div_eq_mul_inv,mul_comm]
  rfl

theorem cycleUnit_character (d N : ℕ) (hd : χ.conductor ≤ d+1)
    (p : Fin (d+N) → k) (a : kˣ) :
    (χ.character (cycleUnit (d+N) p a).val : ℂ)⁻¹ =
      weightJet χ d (initial d N p) := by
  let u := cycleUnit (d+N) p a
  let v := jetUnit d (initial d N p) 1
  have ho (w : unitFiltration k⸨X⸩ 0) : ord k⸨X⸩ (w.val : k⸨X⸩) = ↑(0:ℤ) :=
    (mem_unitGroup_iff_ord_eq_zero _ w.val).mp w.property
  have hmem : u.val / v.val ∈ unitFiltration k⸨X⸩ (d+1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice,Units.val_div_eq_div_val,
      show (u.val : k⸨X⸩) / (v.val : k⸨X⸩) - 1 =
        ((u.val : k⸨X⸩) - (v.val : k⸨X⸩)) / (v.val : k⸨X⸩) by rw [sub_div,div_self v.val.ne_zero],
      div_mem_lattice_iff _ _ _ _ _ (ho v),zero_add,laurent_mem_lattice_iff]
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    by_cases h : i < 0
    · have hz (w : unitFiltration k⸨X⸩ 0) : (w.val : k⸨X⸩).coeff i = 0 :=
        coeff_zero_of_mem_lattice k ((mem_lattice _).mpr (ho w).ge) h
      rw [hz,hz]
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
    rw [show u = cycleUnit (d+N) p a from rfl,cycleUnit_coeff,
      coeffs_initial d N p a 1 _ (by omega)]
    unfold v
    cases j with
    | zero => simp [jetUnit_coeff_zero]
    | succ j =>
      have hj : j < d := by omega
      simpa [coeffs,hj] using (jetUnit_coeff_succ d (initial d N p) 1 ⟨j,hj⟩).symm
  have he := χ.isConductor.trivial _ (unitFiltration_antitone _ hd hmem)
  rw [map_div, div_eq_one] at he
  exact congrArg (fun z : ℂˣ => (z:ℂ)⁻¹) he

variable [Fintype k] [DecidableEq k] (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1)

/-- The coefficient summand in the linear case. -/
theorem linear_gauss (d : ℕ) (hd : χ.conductor = d+1) :
    linearSum d (weightJet χ d) (constantChar χ) Ψ =
      finiteGaussSum χ (psiDt k Ψ hΨ) (gammaDt k Ψ hΨ χ) := by
  letI := unitFiltrationQuotientFintype k⸨X⸩ (Nat.zero_le χ.conductor)
  let e : ((Fin d → k) × kˣ) ≃ UnitFiltrationQuotient k⸨X⸩ 0 χ.conductor (Nat.zero_le _) :=
    hd.symm ▸ jetEquiv k d
  have he (p : Fin d → k) (a : kˣ) :
      e (p,a) = unitFiltrationQuotientMk _ (Nat.zero_le χ.conductor) (jetUnit d p a) := by
    unfold e
    generalize χ.conductor = r at hd ⊢
    subst r
    rfl
  rw [linearSum,finiteGaussSum,← e.sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨p,a⟩ _
  rw [he,finiteGaussSummand_dt,jet_character,hd,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right,jetUnit_coeff,mul_comm (Ψ _)]
  cases d with
  | zero => simp
  | succ d => simp [coeffs]

include hΨ in
theorem linear_unramified (hd : χ.conductor = 0) :
    linearSum 0 (weightJet χ 0) (constantChar χ) Ψ = -1 := by
  have hu : ∀ v ∈ unitFiltration k⸨X⸩ 0, χ.character v = 1 := by
    intro v hv
    apply χ.isConductor.trivial
    rwa [hd]
  have he (a : kˣ) : constantChar χ a = 1 := by
    have h := jetUnit_div 0 default a
    have H := congrArg χ.character h
    rw [map_div,hu _ (jetUnit 0 default 1).property,hu _ (jetUnit 0 default a).property,
      one_div,eq_comm,inv_eq_one] at H
    exact H
  rw [linearSum_zero_inv,weightJet,hu _ (jetUnit 0 default 1).property]
  simp only [he, Units.val_one, inv_one, one_mul]
  have h := AddChar.sum_eq_zero_of_ne_one hΨ
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, AddChar.map_zero_eq_one,add_comm] at h
  exact (Equiv.sum_comp unitsEquivNeZero
    (fun z : {x : k // x ≠ 0} => Ψ z.val)).trans (eq_neg_of_add_eq_zero_left h)

/-- The multiplicative trace for the normalized degree m+1 polynomial. -/
def cycleTrace (m : ℕ) (p : Fin m → k) (a : kˣ) : ℂ :=
  (χ.character (parameterUnit k) : ℂ)^(m+1) *
    (χ.character (constantUnit k a) : ℂ) * (χ.character (cycleUnit m p a).val : ℂ)⁻¹

/-- The full degree d+N+1 trace sum at y = -1 for the phase
f₁t + ⋯ + f_{N+1}t^(N+1), before the determinant sign. -/
def traceSum (d N : ℕ) (f : ℕ → k) : ℂ :=
  ∑ w : (Fin (d+N) → k) × kˣ, cycleTrace χ (d+N) w.1 w.2 *
    Ψ (-FourierNewton.phase f (normalized (d+N) w.1 w.2) (N+1))

theorem traceSum_eq (d N : ℕ) (hd : χ.conductor ≤ d+1) (f : ℕ → k) :
    traceSum χ Ψ d N f =
      (χ.character (parameterUnit k) : ℂ)^(d+N+1) *
        polynomialSum d N f (weightJet χ d) (constantChar χ) Ψ := by
  rw [traceSum,polynomialSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨p,a⟩ _
  rw [cycleTrace,cycleUnit_character χ d N hd]
  change _ * (constantChar χ a : ℂ) * _ * _ = _
  ring

theorem traceSum_linear (d : ℕ) (hd : χ.conductor ≤ d+1)
    (f : ℕ → k) (hf : f 1 = 1) :
    traceSum χ Ψ d 0 f =
      (χ.character (parameterUnit k) : ℂ)^(d+1) *
        linearSum d (weightJet χ d) (constantChar χ) Ψ := by
  rw [traceSum_eq χ Ψ d 0 hd,polynomial_sum_linear d f hf]

/-- Separation of the common polynomial scalar. This holds without
division by the linear sum or the polynomial scalar. -/
theorem traceSum_polynomial (d N : ℕ) (hd : χ.conductor ≤ d+1)
    (f : ℕ → k) (b : kˣ) (hb : (b:k) = ((N+1:ℕ):k) * f (N+1)) :
    traceSum χ Ψ d N f =
      G N f Ψ * (χ.character (constantUnit k b * parameterUnit k ^ N) : ℂ) *
        traceSum χ Ψ d 0 (fun _ => 1) := by
  rw [traceSum_eq χ Ψ d N hd, polynomial_sum _ _ _ _ _ _ b hb,
    traceSum_linear χ Ψ d hd _ rfl, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    _root_.pow_add,_root_.pow_add,_root_.pow_add]
  change _ * ((χ.character (constantUnit k b) : ℂ) * _ * _) = _
  ring

end
end GL3LLC.Fourier
