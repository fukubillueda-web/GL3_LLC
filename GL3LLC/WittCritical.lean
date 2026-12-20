import GL3LLC.WittResidual
import GL3LLC.LaurentArtinSchreier
import GL3LLC.FourierUniformizer

/-!
# The critical Laurent parameter for a standard Witt vector

The differential of the monomial of degree `3 − m` determines the new
base parameter. The residual Witt differential measures the order of its
derivative, and the initial differential bound gives the depth of the
change of base parameter.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.WittPolar

open HahnSeries Fourier

noncomputable section

variable {k : Type} [Field k] {n : ℕ}

/-- The tame monomial of signed degree `3 - m`. -/
def criticalB (m : ℕ) (c : kˣ) : k⸨X⸩ := single (3 - (m : ℤ)) (c : k)

theorem criticalB_eq (m : ℕ) (c : kˣ) :
    criticalB m c = HahnSeries.C (c : k) * (single (1 : ℤ) (1 : k)) ^ (3 - (m : ℤ)) := by
  rw [criticalB, ← RatFunc.single_zpow, C_apply, single_mul_single, zero_add, mul_one]

theorem criticalB_ne_zero (m : ℕ) (c : kˣ) : criticalB m c ≠ 0 := single_ne_zero c.ne_zero

/-- The image of the base parameter at the critical normalization. -/
def criticalT (a : Vector k n) (m : ℕ) (c : kˣ) : k⸨X⸩ :=
  criticalB m c / critical a m

theorem ord_laurent [Finite k] {x : k⸨X⸩} (hx : x ≠ 0) :
    ord k⸨X⸩ x = (x.order : WithTop ℤ) := by
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff k⸨X⸩).mpr hx)
  have hle := order_le_of_coeff_ne_zero (laurent_coeff_ne_zero_of_ord k hj.symm)
  have hge : j ≤ x.order := by
    by_contra! h
    exact hx (coeff_order_eq_zero.mp
      (coeff_zero_of_mem_lattice k ((mem_lattice _).mpr hj.le) h))
  rw [← hj, le_antisymm hge hle]

theorem ord_criticalB [Finite k] (m : ℕ) (c : kˣ) :
    ord k⸨X⸩ (criticalB m c) = ↑(3 - (m : ℤ)) := by
  rw [ord_laurent (criticalB_ne_zero m c), criticalB, order_single c.ne_zero]

variable [CharP k 3]

theorem euler_criticalB (m : ℕ) (c : kˣ) :
    euler k (criticalB m c) = -(m : k⸨X⸩) * criticalB m c := by
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  rw [criticalB, euler_single, Int.cast_sub, Int.cast_ofNat, h3, zero_sub, Int.cast_natCast,
    ← single_zero_natCast, ← single_neg, single_mul_single, zero_add]

variable (a : Vector k n) (m : ℕ) (c : kˣ) (ha : Standard a)
  (hm : m = weight a) (hpos : 0 < m) (hp : ¬ 3 ∣ m)

include ha hm hpos hp

theorem criticalT_ne_zero : criticalT a m c ≠ 0 :=
  div_ne_zero (criticalB_ne_zero m c) (critical_ne_zero a m ha hm hpos hp)

theorem criticalT_mul : criticalT a m c * critical a m = criticalB m c :=
  div_mul_cancel₀ _ (critical_ne_zero a m ha hm hpos hp)

/-- Characteristic three changes the factor `3 - m` into `-m`. -/
theorem derivative_criticalB :
    LaurentSeries.derivative k (criticalB m c) = -D a * criticalT a m c := by
  have hu : (m : k⸨X⸩) ≠ 0 := (CharP.cast_eq_zero_iff k⸨X⸩ 3 m).not.mpr hp
  have hc : single 1 1 * D a = critical a m * (m : k⸨X⸩) :=
    (div_mul_cancel₀ _ hu).symm
  apply mul_left_cancel₀ (single_ne_zero (a := (1 : ℤ)) (one_ne_zero : (1 : k) ≠ 0))
  calc
    _ = -(m : k⸨X⸩) * criticalB m c := euler_criticalB m c
    _ = -(single 1 1 * D a) * criticalT a m c := by
      rw [hc, ← criticalT_mul a m c ha hm hpos hp]
      ring
    _ = _ := by ring

/-- The residual Witt differential is precisely the critical logarithmic
differential. -/
theorem D_criticalT :
    D (a + last n (critical a m)) =
      -critical a m * LaurentSeries.derivative k (criticalT a m c) / criticalT a m c := by
  have h := derivative_criticalB a m c ha hm hpos hp
  rw [← criticalT_mul a m c ha hm hpos hp, LaurentSupport.derivative_mul] at h
  rw [D_add_last, eq_div_iff (criticalT_ne_zero a m c ha hm hpos hp)]
  linear_combination h

variable [Finite k]

theorem ord_critical : ord k⸨X⸩ (critical a m) = ↑(-(m : ℤ)) := by
  rw [ord_laurent (critical_ne_zero a m ha hm hpos hp), order_critical a m ha hm hpos hp]

theorem ord_criticalT : ord k⸨X⸩ (criticalT a m c) = 3 := by
  rw [criticalT, ord_div, ord_criticalB, ord_critical a m ha hm hpos hp]
  change (↑((3 - (m : ℤ)) - -(m : ℤ)) : WithTop ℤ) = ↑(3 : ℤ)
  rw [WithTop.coe_inj]
  omega

omit hp in
theorem ord_D : ord k⸨X⸩ (D a) = ↑(-(m : ℤ) - 1) := by
  have hne := ne_zero_of_weight_pos a (hm ▸ hpos)
  rw [ord_laurent (D_ne_zero a ha hne), order_D a ha hne, ← hm]

theorem ord_derivative_criticalB :
    ord k⸨X⸩ (LaurentSeries.derivative k (criticalB m c)) = ↑(2 - (m : ℤ)) := by
  rw [derivative_criticalB a m c ha hm hpos hp, ord_mul, ord_neg, ord_D a m ha hm hpos,
    ord_criticalT a m c ha hm hpos hp]
  change (↑((-(m : ℤ) - 1) + 3) : WithTop ℤ) = ↑(2 - (m : ℤ))
  rw [WithTop.coe_inj]
  omega

/-- Either the critical parameter has zero derivative and the residual
Witt vector vanishes, or the residual pole and derivative have complementary
orders. -/
theorem critical_cases :
    let z := a + last n (critical a m)
    let dt := LaurentSeries.derivative k (criticalT a m c)
    (dt = 0 ∧ z = 0) ∨
      ∃ W : ℕ, 1 ≤ W ∧ W ≤ m - 1 ∧ ord k⸨X⸩ dt = ↑((W : ℤ) + 2) ∧
        Fil (m - W) z ∧ ord k⸨X⸩ (D z) = ↑(-((m - W : ℕ) : ℤ) - 1) := by
  let z := a + last n (critical a m)
  let dt := LaurentSeries.derivative k (criticalT a m c)
  have he : dt = D z * criticalT a m c / -critical a m := by
    rw [eq_div_iff (neg_ne_zero.mpr (critical_ne_zero a m ha hm hpos hp)), mul_comm dt]
    exact ((eq_div_iff (criticalT_ne_zero a m c ha hm hpos hp)).mp
      (D_criticalT a m c ha hm hpos hp)).symm
  rcases residual a m ha hm hpos hp with ⟨hd, hz⟩ | ⟨j, hj, hjm, hfil, hne, ho⟩
  · left
    change dt = 0 ∧ z = 0
    exact ⟨by rw [he, show D z = 0 from hd, zero_mul, zero_div], hz⟩
  have hd : ord k⸨X⸩ (D z) = ↑(-(j : ℤ) - 1) := by rw [ord_laurent hne, ho]
  right
  refine ⟨m - j, by omega, by omega, ?_, ?_, ?_⟩
  · change ord k⸨X⸩ dt = _
    rw [he, ord_div, ord_mul, hd, ord_criticalT a m c ha hm hpos hp,
      ord_neg, ord_critical a m ha hm hpos hp]
    change (↑((-(j : ℤ) - 1) + 3 - -(m : ℤ)) : WithTop ℤ) = ↑(((m - j : ℕ) : ℤ) + 2)
    rw [WithTop.coe_inj]
    omega
  · rwa [show m - (m - j) = j by omega]
  · rw [show m - (m - j) = j by omega]
    exact hd

/-- The initial approximation to the differential forces both ratios
into the principal-unit layer of depth `⌊m/2⌋ + 1`. -/
theorem critical_close (t : k⸨X⸩) (ht : ord k⸨X⸩ t = 3)
    (hclose : D a + LaurentSeries.derivative k (criticalB m c) / t ∈
      lattice k⸨X⸩ (-(((m + 1) / 2 : ℕ) : ℤ))) :
    criticalT a m c / t - 1 ∈ lattice k⸨X⸩ (↑(m / 2 : ℕ) + 1) ∧
    critical a m / (criticalB m c / t) - 1 ∈ lattice k⸨X⸩ (↑(m / 2 : ℕ) + 1) ∧
    ∃ y : unitFiltration k⸨X⸩ 1,
      (y.val : k⸨X⸩) ^ 2 = critical a m / (criticalB m c / t) := by
  have ht0 : t ≠ 0 := (ord_ne_top_iff _).mp (by rw [ht]; simp)
  have hd := D_ne_zero a ha (ne_zero_of_weight_pos a (hm ▸ hpos))
  have he : criticalT a m c / t - 1 =
      -(D a + LaurentSeries.derivative k (criticalB m c) / t) / D a := by
    rw [derivative_criticalB a m c ha hm hpos hp]
    field_simp
    ring
  have hT : criticalT a m c / t - 1 ∈ lattice k⸨X⸩ (↑(m / 2 : ℕ) + 1) := by
    rw [he, div_mem_lattice_iff _ _ _ _ _ (ord_D a m ha hm hpos),
      show -(m : ℤ) - 1 + (↑(m / 2 : ℕ) + 1) = -(((m + 1) / 2 : ℕ) : ℤ) by omega]
    exact neg_mem hclose
  have hT0 := criticalT_ne_zero a m c ha hm hpos hp
  let r := Units.mk0 _ (div_ne_zero hT0 ht0)
  have hr : r ∈ unitFiltration k⸨X⸩ (m / 2 + 1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Nat.cast_add, Nat.cast_one]
    exact hT
  have hi : ((r⁻¹ : k⸨X⸩ˣ) : k⸨X⸩) = critical a m / (criticalB m c / t) := by
    change (criticalT a m c / t)⁻¹ = _
    rw [criticalT, inv_div, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm]
  refine ⟨hT, ?_, ?_⟩
  · rw [← hi]
    have h := (mem_unitFiltration_succ_iff_sub_mem_lattice _ _ _).mp
      ((unitFiltration _ _).inv_mem hr)
    rwa [Nat.cast_add, Nat.cast_one] at h
  · have hc : residueCharacteristic k⸨X⸩ = 3 := ringChar.eq _ 3
    let s : unitFiltration k⸨X⸩ 1 :=
      ⟨r⁻¹, unitFiltration_antitone _ (by omega) ((unitFiltration _ _).inv_mem hr)⟩
    obtain ⟨y, hy⟩ := (principal_pow_bijective k⸨X⸩ hc 2 (by decide)).surjective s
    refine ⟨y, ?_⟩
    rw [← hi, ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow]
    exact congrArg (fun z : unitFiltration k⸨X⸩ 1 => (z.val : k⸨X⸩)) hy

end

end GL3LLC.WittPolar
