import GL3LLC.StationaryActualBetaOrder

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryActualPrincipalUnits

open GL3LLC.StationaryActualBetaOrder

/-! The manuscript's actual principal factors as units of the valuation
ring. Unit membership is obtained from their proved valuation zero. -/

section Field

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- Every field element of order zero is the value of a unit of the
valuation ring. Both the element and its field inverse are integral. -/
theorem exists_ring_unit_of_ord_eq_zero
    (x : E) (hx : ord E x = 0) :
    ∃ u : (ringOfIntegers E)ˣ, ((u : ringOfIntegers E) : E) = x := by
  have hx0 : x ≠ 0 := (ord_ne_top_iff E).mp (by simp [hx])
  have hxint : x ∈ ringOfIntegers E :=
    (mem_lattice_zero_iff E).1 (by rw [mem_lattice, hx]; rfl)
  have hxinvint : x⁻¹ ∈ ringOfIntegers E :=
    (mem_lattice_zero_iff E).1 (by rw [mem_lattice, ord_inv, hx]; simp)
  let u : (ringOfIntegers E)ˣ :=
    { val := ⟨x, hxint⟩
      inv := ⟨x⁻¹, hxinvint⟩
      val_inv := by apply Subtype.ext; exact mul_inv_cancel₀ hx0
      inv_val := by apply Subtype.ext; exact inv_mul_cancel₀ hx0 }
  exact ⟨u, rfl⟩

/-- Adding an element of positive order to one gives an element of order
zero, by the unequal-order addition formula. -/
theorem one_add_order_eq_zero_of_pos
    (x : E) (hx : (0 : WithTop ℤ) < ord E x) :
    ord E (1 + x) = 0 := by
  have hne : ord E (1 : E) ≠ ord E x := by
    simpa only [ord_one] using ne_of_lt hx
  rw [ord_add_eq_min E hne, ord_one, min_eq_left hx.le]

/-- When beta has the larger pole, the low stationary factor is a unit. -/
theorem low_principal_factor_order
    (beta c : E) (m d : ℕ)
    (hbeta : ord E beta = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (hc : ord E c = ((-3 * (d : ℤ) : ℤ) : WithTop ℤ))
    (hlo : 3 * d < m) : ord E (1 + c / beta) = 0 := by
  apply one_add_order_eq_zero_of_pos E
  rw [ord_div, hc, hbeta]
  change ((0 : ℤ) : WithTop ℤ) <
    ((-3 * (d : ℤ) - -(m : ℤ) : ℤ) : WithTop ℤ)
  exact WithTop.coe_lt_coe.mpr (by omega)

/-- When c has the larger pole, the high stationary factor is a unit. -/
theorem high_principal_factor_order
    (beta c : E) (m d : ℕ)
    (hbeta : ord E beta = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (hc : ord E c = ((-3 * (d : ℤ) : ℤ) : WithTop ℤ))
    (hhi : m < 3 * d) : ord E (1 + beta / c) = 0 := by
  apply one_add_order_eq_zero_of_pos E
  rw [ord_div, hbeta, hc]
  change ((0 : ℤ) : WithTop ℤ) <
    ((-(m : ℤ) - (-3 * (d : ℤ)) : ℤ) : WithTop ℤ)
  exact WithTop.coe_lt_coe.mpr (by omega)

end Field

/-- Construct the actual principal ring unit in either strict stationary
case. The Teichmuller parameter and ramification index supply all order
and unit hypotheses. -/
theorem actual_principal_ring_units
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (hram : ramificationIndex F E = 3)
    (m d : ℕ)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (a : ResidueField E) (ha : a ≠ 0)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
    (3 * d < m → ∃ u : (ringOfIntegers E)ˣ,
      ((u : ringOfIntegers E) : E) = 1 + algebraMap F E c / beta) ∧
    (m < 3 * d → ∃ u : (ringOfIntegers E)ˣ,
      ((u : ringOfIntegers E) : E) = 1 + beta / algebraMap F E c) := by
  let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
  change (3 * d < m → ∃ u : (ringOfIntegers E)ˣ,
    ((u : ringOfIntegers E) : E) = 1 + algebraMap F E c / beta) ∧
    (m < 3 * d → ∃ u : (ringOfIntegers E)ˣ,
    ((u : ringOfIntegers E) : E) = 1 + beta / algebraMap F E c)
  have hbeta : ord E beta = ((-(m : ℤ) : ℤ) : WithTop ℤ) :=
    teichmuller_uniformizer_zpow_order E m pi hpi a ha
  have hcE : ord E (algebraMap F E c) =
      ((-3 * (d : ℤ) : ℤ) : WithTop ℤ) := by
    rw [ord_algebraMap, hram, hc]
    change (3 : ℕ) • ((-(d : ℤ) : ℤ) : WithTop ℤ) =
      ((-3 * (d : ℤ) : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul]
    norm_num [nsmul_eq_mul]
  constructor
  · intro hlo
    exact exists_ring_unit_of_ord_eq_zero E _
      (low_principal_factor_order E beta (algebraMap F E c) m d hbeta hcE hlo)
  · intro hhi
    exact exists_ring_unit_of_ord_eq_zero E _
      (high_principal_factor_order E beta (algebraMap F E c) m d hbeta hcE hhi)

end GL3LLC.StationaryActualPrincipalUnits
