import GL3LLC.FourierDegreeOne
import GL3LLC.LaurentRamification
import GL3LLC.FourierDt
import GL3LLC.WittStandard

/-!
# Character evaluation by three tame restrictions

For a Laurent series of order `j`, use the coordinates `t^N u`, `t^N`,
`t^(N+1)`, where `u` is the unit part. The order of every substitution
exceeds the given Swan bound. Its pullback character is therefore tame.
Evaluating the three restrictions on the parameter recovers the original
character value, including when `j` is negative.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Evaluation

open LaurentEmbedding LaurentEmbedding.Extension WittPolar

noncomputable section

variable {k : Type} [Field k] [Finite k]

/-- The power of `t` used to make each map tame and deep enough. -/
def N (c : ℕ) : ℕ := 3*c + 1

/-- The unit after removal of the signed power of the parameter. -/
def unitPart (g : k⸨X⸩ˣ) : k⸨X⸩ˣ :=
  g / parameterUnit k ^ unitOrder k⸨X⸩ g

theorem decompose (g : k⸨X⸩ˣ) :
    g = parameterUnit k ^ unitOrder k⸨X⸩ g * unitPart g :=
  (mul_div_cancel _ _).symm

theorem unitPart_ord (g : k⸨X⸩ˣ) : ord k⸨X⸩ (unitPart g : k⸨X⸩) = 0 := by
  have ho (j : ℤ) : ord k⸨X⸩ ((parameterUnit k : k⸨X⸩) ^ j) = (j : WithTop ℤ) := by
    rw [ord_zpow, parameterUnit_ord]
    cases j with
    | ofNat d => simp
    | negSucc d => rw [negSucc_zsmul]; simp [Int.negSucc_eq]
  rw [unitPart, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, ord_div, ho,
    ord_coe_eq_unitOrder, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero]

/-- A substitution of positive order prime to three. -/
structure Chart (k : Type) [Field k] (n : ℕ) where
  T : k⸨X⸩ˣ
  order_eq : (T : k⸨X⸩).order = (n : ℤ)
  pos : 0 < n
  prime : ¬ 3 ∣ n

namespace Chart

variable {n : ℕ} (A : Chart k n)

omit [Finite k] in
theorem positive : 0 < (A.T : k⸨X⸩).order := by
  rw [A.order_eq]
  exact_mod_cast A.pos

omit [Finite k] in
theorem degree : Module.finrank k⸨X⸩ (Extension (A.T : k⸨X⸩) A.positive) = n := by
  rw [Extension.degree, A.order_eq, Int.toNat_natCast]

omit [Finite k] in
theorem derivative [CharP k 3] :
    LaurentSeries.derivative k (A.T : k⸨X⸩) ≠ 0 ∧
      (LaurentSeries.derivative k (A.T : k⸨X⸩)).order = (n : ℤ) - 1 :=
  derivative_order _ A.positive n A.order_eq A.prime

omit [Finite k] in
theorem separable [CharP k 3] :
    Algebra.IsSeparable k⸨X⸩ (Extension (A.T : k⸨X⸩) A.positive) :=
  (separable_iff _ A.positive).mpr A.derivative.1

/-- Restriction along the substitution determined by this chart. -/
def line (χ : ContinuousQuasiChar k⸨X⸩) : ContinuousQuasiChar k⸨X⸩ :=
  let p := pullLine k⸨X⸩ (Extension (A.T : k⸨X⸩) A.positive)
  p χ

theorem line_parameter (χ : ContinuousQuasiChar k⸨X⸩) :
    A.line χ (parameterUnit k) = χ A.T := by
  rw [line, pullLine_apply]
  apply congrArg χ
  apply Units.ext
  exact Extension.parameter _ A.positive

/-- Every target principal unit becomes a source unit of depth at least `n`. -/
theorem principal_depth (u : k⸨X⸩ˣ) (hu : u ∈ unitFiltration k⸨X⸩ 1) :
    Units.map (algebraMap k⸨X⸩ (Extension (A.T : k⸨X⸩) A.positive)).toMonoidHom u ∈
      unitFiltration (Extension (A.T : k⸨X⸩) A.positive) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero A.pos.ne'
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, mem_lattice, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, ← map_one (algebraMap k⸨X⸩ (Extension (A.T : k⸨X⸩) A.positive)),
    ← map_sub, ord_algebraMap, ramification, A.order_eq, Int.toNat_natCast]
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, mem_lattice] at hu
  have h := nsmul_le_nsmul_right hu (m+1)
  simpa only [← WithTop.coe_nsmul, nsmul_eq_mul, zero_add, Nat.cast_one, mul_one] using h

theorem tame (χ : ContinuousQuasiChar k⸨X⸩) (hχ : sw χ < n) :
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ (A.line χ) 1 := by
  have ht := ((canonicalLocalQuasiCharData k⸨X⸩ χ).trivialOnUnitFiltration_iff n).mpr
    (by unfold sw at hχ; omega)
  intro u hu
  exact ht _ (A.principal_depth u hu)

theorem sw_line (χ : ContinuousQuasiChar k⸨X⸩) (hχ : sw χ < n) : sw (A.line χ) = 0 := by
  have hc := ((canonicalLocalQuasiCharData k⸨X⸩ (A.line χ)).trivialOnUnitFiltration_iff 1).mp
    (A.tame χ hχ)
  exact Nat.sub_eq_zero_of_le hc

end Chart

private theorem order_power (k : Type) [Field k] [Finite k] (n : ℕ) :
    ((parameterUnit k ^ n : k⸨X⸩ˣ) : k⸨X⸩).order = (n : ℤ) := by
  apply WithTop.coe_eq_coe.mp
  rw [← ord_laurent (parameterUnit k ^ n).ne_zero, Units.val_pow_eq_pow_val,
    ord_pow, parameterUnit_ord]
  simp

/-- Substitute `t^N u`. -/
def first (c : ℕ) (g : k⸨X⸩ˣ) : Chart k (N c) where
  T := parameterUnit k ^ N c * unitPart g
  order_eq := by
    apply WithTop.coe_eq_coe.mp
    rw [← ord_laurent (parameterUnit k ^ N c * unitPart g).ne_zero,
      Units.val_mul, ord_mul, unitPart_ord, add_zero,
      ord_laurent (parameterUnit k ^ N c).ne_zero, order_power]
  pos := Nat.succ_pos _
  prime := by unfold N; omega

/-- Substitute `t^N`. -/
def second (k : Type) [Field k] [Finite k] (c : ℕ) : Chart k (N c) where
  T := parameterUnit k ^ N c
  order_eq := order_power k _
  pos := Nat.succ_pos _
  prime := by unfold N; omega

/-- Substitute `t^(N+1)`. -/
def third (k : Type) [Field k] [Finite k] (c : ℕ) : Chart k (N c + 1) where
  T := parameterUnit k ^ (N c + 1)
  order_eq := order_power k _
  pos := Nat.succ_pos _
  prime := by unfold N; omega

theorem tame_lines (χ : ContinuousQuasiChar k⸨X⸩) (c : ℕ) (hχ : sw χ ≤ c) (g : k⸨X⸩ˣ) :
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ ((first c g).line χ) 1 ∧
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ ((second k c).line χ) 1 ∧
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ ((third k c).line χ) 1 := by
  have h : sw χ < N c := by unfold N; omega
  exact ⟨Chart.tame _ χ h, Chart.tame _ χ h, Chart.tame _ χ (Nat.lt_succ_of_lt h)⟩

/-- The quotient formula is a character identity even before imposing the
Swan bound. With that bound, all three restrictions are tame. -/
theorem character_evaluation (χ : ContinuousQuasiChar k⸨X⸩) (c : ℕ) (g : k⸨X⸩ˣ) :
    χ g = (first c g).line χ (parameterUnit k) / (second k c).line χ (parameterUnit k) *
      ((third k c).line χ (parameterUnit k) / (second k c).line χ (parameterUnit k)) ^
        unitOrder k⸨X⸩ g := by
  rw [Chart.line_parameter, Chart.line_parameter, Chart.line_parameter]
  change χ g = χ (parameterUnit k ^ N c * unitPart g) / χ (parameterUnit k ^ N c) *
    (χ (parameterUnit k ^ (N c + 1)) / χ (parameterUnit k ^ N c)) ^ unitOrder k⸨X⸩ g
  rw [pow_succ, map_mul, map_mul, mul_div_cancel_left, mul_div_cancel_left,
    ← map_zpow, ← map_mul, mul_comm, ← decompose]

end

end GL3LLC.Fourier.Evaluation
