import GL3LLC.CubicStationaryArithmetic
import LanglandsFirstMainLemma.LocalField.Lattices
import Mathlib.Tactic

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryPrincipalFactorStability

open GL3LLC.CubicStationaryArithmetic

/-! Precision of the actual stationary principal factors. These are
field-valued congruences; no correction-character identity is assumed. -/

section Field

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- In the case where beta dominates, dividing the coefficient error by
beta raises its depth by `m`. -/
theorem low_principal_factor_sub_mem_lattice
    (beta c cModel : E) (m : ℕ) (t : ℤ)
    (hbeta : ord E beta = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (hrem : c - cModel ∈ lattice E t) :
    (1 + c / beta) - (1 + cModel / beta) ∈
      lattice E (t + (m : ℤ)) := by
  have hinv : beta⁻¹ ∈ lattice E (m : ℤ) := by
    rw [mem_lattice, ord_inv, hbeta]
    simp
  have hdiff : (1 + c / beta) - (1 + cModel / beta) =
      (c - cModel) * beta⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [hdiff]
  exact mul_mem_lattice E hrem hinv

/-- In the case where the coefficient dominates, replacing it in the
reciprocal factor changes depth by `6*d-m`. -/
theorem high_principal_factor_sub_mem_lattice
    (beta c cModel : E) (m d : ℕ) (t : ℤ)
    (hbeta : ord E beta = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (hc : ord E c = ((-3 * (d : ℤ) : ℤ) : WithTop ℤ))
    (hcModel : ord E cModel = ((-3 * (d : ℤ) : ℤ) : WithTop ℤ))
    (hrem : c - cModel ∈ lattice E t) :
    (1 + beta / c) - (1 + beta / cModel) ∈
      lattice E (t + 6 * (d : ℤ) - (m : ℤ)) := by
  have hc0 : c ≠ 0 := (ord_ne_top_iff E).mp (by rw [hc]; exact WithTop.coe_ne_top)
  have hcModel0 : cModel ≠ 0 :=
    (ord_ne_top_iff E).mp (by rw [hcModel]; exact WithTop.coe_ne_top)
  have hbetamem : beta ∈ lattice E (-(m : ℤ)) := by
    exact (mem_lattice E).2 (le_of_eq hbeta.symm)
  have hinv : (c * cModel)⁻¹ ∈ lattice E (6 * (d : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_mul, hc, hcModel]
    rw [← WithTop.coe_add, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
    norm_cast
    omega
  have hprod1 := mul_mem_lattice E hbetamem hrem
  have hneg := (lattice E (-(m : ℤ) + t)).neg_mem hprod1
  have hprod := mul_mem_lattice E hneg hinv
  have hdiff : (1 + beta / c) - (1 + beta / cModel) =
      -(beta * (c - cModel)) * (c * cModel)⁻¹ := by
    field_simp
    ring
  rw [hdiff]
  have hdepth : -(m : ℤ) + t + 6 * (d : ℤ) =
      t + 6 * (d : ℤ) - (m : ℤ) := by ring
  rw [hdepth] at hprod
  exact hprod

end Field

/-- Both errors used to replace the actual coefficient by its pure
Laurent model reach the full correction precision in the low case. -/
theorem low_principal_factor_correction_depths
    {m w d : ℕ} (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hlo : 3 * d < m) :
    3 * (w : ℤ) - (m : ℤ) + 1 ≤
        3 * ((corrR m w : ℤ) + 1 - (d : ℤ)) + (m : ℤ) ∧
      3 * (w : ℤ) - (m : ℤ) + 1 ≤
        (w : ℤ) - 3 * (d : ℤ) + (m : ℤ) := by
  unfold corrR
  omega

/-- Both errors used to replace the actual coefficient by its pure
Laurent model reach the full correction precision in the high case. -/
theorem high_principal_factor_correction_depths
    {m w d : ℕ} (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hhi : m < 3 * d) :
    3 * (w : ℤ) - (m : ℤ) + 1 ≤
        3 * ((corrR m w : ℤ) + 1 - (d : ℤ)) + 6 * (d : ℤ) - (m : ℤ) ∧
      3 * (w : ℤ) - (m : ℤ) + 1 ≤
        (w : ℤ) - 3 * (d : ℤ) + 6 * (d : ℤ) - (m : ℤ) := by
  unfold corrR
  omega

end GL3LLC.StationaryPrincipalFactorStability
