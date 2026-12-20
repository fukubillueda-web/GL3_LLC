import GL3LLC.CyclicCubicVariation
import GL3LLC.CyclicCubicDerivative

/-!
# Conjugation quotients of a cubic character at twice the break

For an inducing character of Swan exponent 2b, the second conjugation
quotient is unramified. Its uniformizer value is determined by the
degree-2b digit of the second quotient of the uniformizer. Both character
quotients have cube one, and the first has Swan exponent b when b is
prime to three.
-/

open LanglandsFirstMainLemma Filter Topology

namespace GL3LLC.CyclicCubicQuotient

open CyclicCubicVariation StationaryQuadraticConductor

section Quotient

variable {F E : Type} [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (g : E ≃ₐ[F] E) (χ : ContinuousQuasiChar E)

local notation "G" => Units.map g.toAlgHom.toMonoidHom

/-- Continuity on the multiplicative group follows from preservation of
all principal-unit subgroups. -/
theorem units_continuous : Continuous (G : Eˣ →* Eˣ) := by
  apply continuous_of_continuousAt_one G
  change Tendsto G (𝓝 (1 : Eˣ)) (𝓝 (G 1))
  rw [map_one]
  apply ((unitFiltration_hasBasis_nhds_one E).tendsto_iff
    (unitFiltration_hasBasis_nhds_one E)).mpr
  intro n _
  refine ⟨n, trivial, ?_⟩
  intro x hx
  change G x ∈ unitFiltration E (n + 1)
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, mem_lattice]
  change _ ≤ ord E (g (x : E) - 1)
  rw [← map_one g, ← map_sub, ord_galoisConjugate F E g]
  exact (mem_lattice E).mp ((mem_unitFiltration_succ_iff_sub_mem_lattice E n x).mp hx)

/-- The ratio of the conjugated character to the given one. -/
noncomputable def quotient : ContinuousQuasiChar E :=
  χ.comp ⟨G, units_continuous g⟩ / χ

theorem quotient_apply (x : Eˣ) : quotient g χ x = χ (G x) / χ x := rfl

theorem quotient_eq (x : Eˣ) : quotient g χ x = χ (G x / x) := by
  rw [quotient_apply, map_div]

private theorem quotient_unit (x : Eˣ) : G x / x ∈ unitGroup E := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr x.ne_zero)
  rw [mem_unitGroup_iff_ord_eq_zero, Units.val_div_eq_div_val, ord_div]
  change ord E (g (x : E)) - ord E (x : E) = 0
  rw [ord_galoisConjugate F E g, ← hn]
  simp

private theorem telescoping [IsGalois F E] (hdeg : Module.finrank F E = 3) (x : Eˣ) :
    quotient g χ x * quotient g χ (G x) * quotient g χ (G (G x)) = 1 := by
  have h3 : G (G (G x)) = x := by
    apply Units.ext
    change g (g (g (x : E))) = (x : E)
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_two, ← pow_succ,
      CyclicCubicDerivative.cube F E hdeg, AlgEquiv.one_apply]
  rw [quotient_apply, quotient_apply, quotient_apply, h3]
  rw [mul_comm (χ (G x) / _), div_mul_div_cancel, div_mul_div_cancel, div_self']

end Quotient

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (g : E ≃ₐ[F] E) (b : ℕ) (hb : 0 < b)
  (hbreak : ord E (g (pi : E) / (pi : E) - 1) = ((b : ℤ) : WithTop ℤ))
  (χ : ContinuousQuasiChar E) (hχ : IsMultiplicativeConductor E χ (2 * b + 1))

local notation "G" => Units.map g.toAlgHom.toMonoidHom
local notation "ν" => quotient g χ
local notation "ν₂" => quotient g (quotient g χ)
local notation "p" => Units.mk0 (pi : E) hpi.ne_zero
local notation:max "T" z:max => (algebraMap F E (teichmuller F z : F))

omit [Module.Finite F E] in
include hpi in
private theorem lift_mem (z : ResidueField F) :
    T z * (pi : E) ^ b ∈ lattice E (b : ℤ) := by
  have hz : T z ∈ lattice E 0 := (mem_lattice_zero_iff E).mpr
    (algebraMap (ringOfIntegers F) (ringOfIntegers E) (teichmuller F z)).property
  have hp : (pi : E) ^ b ∈ lattice E (b : ℤ) := by
    rw [mem_lattice, ord_pow, ord_uniformizer E hpi]
    simp
  simpa only [zero_add] using mul_mem_lattice E hz hp

include hχ in
private theorem equal_of_same_digit {u v : Eˣ} (hu : u ∈ unitGroup E) (hv : v ∈ unitGroup E)
    {t : E} (hu' : (u : E) - 1 - t ∈ lattice E ((2 * b + 1 : ℕ) : ℤ))
    (hv' : (v : E) - 1 - t ∈ lattice E ((2 * b + 1 : ℕ) : ℤ)) :
    χ u = χ v := by
  have he := sub_mem_lattice E hu' hv'
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at he
  have hd := hχ.trivial _ ((div_mem_unitFiltration_iff_congruentAtDepth E _ u v hu hv).mpr
    ((congruentAtDepth_iff_sub_mem_lattice E _ _ _).mpr he))
  rwa [map_div, div_eq_one] at hd

include hdeg hres hpi hb hbreak hχ

/-- The second conjugation quotient has conductor zero. -/
theorem second_unramified : IsMultiplicativeConductor E ν₂ 0 := by
  apply IsMultiplicativeConductor.of_zero
  intro x hx
  rw [unitFiltration_zero] at hx
  rw [quotient_eq, quotient_eq]
  apply hχ.trivial
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_div_eq_div_val,
    Units.coe_map, Units.val_div_eq_div_val]
  exact double_quotient F E hdeg hres pi hpi g b hb hbreak hx

/-- The unramified quotient is determined by its value at π. -/
theorem second_eq_one_iff : ν₂ = 1 ↔ ν₂ p = 1 := by
  refine ⟨fun ht => by rw [ht]; rfl, fun ht => ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr x.ne_zero)
  have hu : x / p ^ n ∈ unitFiltration E 0 := by
    rw [unitFiltration_zero, mem_unitGroup_iff_ord_eq_zero, Units.val_div_eq_div_val,
      Units.val_zpow_eq_zpow_val, ord_div, ← hn,
      show ord E ((p : E) ^ n) = (n : WithTop ℤ) from ord_uniformizer_zpow E hpi n]
    simp
  have he := (second_unramified F E hdeg hres pi hpi g b hb hbreak χ hχ).trivial _ hu
  rw [map_div, map_zpow, ht, one_zpow, div_one] at he
  exact he

/-- Evaluate the second quotient at π using any representative of the
predicted displacement. -/
theorem second_uniformizer (a : ResidueField F)
    (ha : g (pi : E) / (pi : E) - 1 - T a * (pi : E) ^ b ∈ lattice E ((b + 1 : ℕ) : ℤ))
    (x : Eˣ) (hx : (x : E) - 1 = T ((b : ResidueField F) * a ^ 2) * (pi : E) ^ (2 * b)) :
    ν₂ p = χ x := by
  have hu : x ∈ unitGroup E := by
    apply unitFiltration_le_unitGroup E 1
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hx]
    exact lattice_antitone E (by omega) (lift_mem F E pi hpi (2 * b) _)
  rw [quotient_eq, quotient_eq]
  apply equal_of_same_digit E b χ hχ (quotient_unit g _) hu
    (t := T ((b : ResidueField F) * a ^ 2) * (pi : E) ^ (2 * b))
  · rw [Units.val_div_eq_div_val, Units.coe_map, Units.val_div_eq_div_val]
    exact double_digit F E hdeg hres pi hpi g b hb hbreak a ha
  · rw [hx, sub_self]
    simp

/-- A representative of the prescribed digit exists in the last unit
layer on which χ can be nontrivial. -/
theorem exists_second_uniformizer (a : ResidueField F)
    (ha : g (pi : E) / (pi : E) - 1 - T a * (pi : E) ^ b ∈ lattice E ((b + 1 : ℕ) : ℤ)) :
    ∃ x : Eˣ, x ∈ unitFiltration E (2 * b) ∧
      (x : E) - 1 = T ((b : ResidueField F) * a ^ 2) * (pi : E) ^ (2 * b) ∧ ν₂ p = χ x := by
  let z := (b : ResidueField F) * a ^ 2
  have hpos : 0 < 2 * b := by omega
  let x := positiveUnitOfLattice E hpos ⟨_, lift_mem F E pi hpi (2 * b) z⟩
  have hx : (x.val : E) - 1 = T z * (pi : E) ^ (2 * b) := by
    rw [show (x.val : E) = 1 + T z * (pi : E) ^ (2 * b) from
      coe_positiveUnitOfLattice E hpos _, add_sub_cancel_left]
  exact ⟨x.val, x.property, hx,
    second_uniformizer F E hdeg hres pi hpi g b hb hbreak χ hχ a ha x.val hx⟩

/-- The second quotient is invariant under conjugation since the quotient
of conjugates of any argument is an integral unit. -/
theorem second_invariant (x : Eˣ) : ν₂ (G x) = ν₂ x := by
  have hu := quotient_unit g x
  rw [← unitFiltration_zero] at hu
  have he := (second_unramified F E hdeg hres pi hpi g b hb hbreak χ hχ).trivial _ hu
  rwa [map_div, div_eq_one] at he

section Cubes

variable [IsGalois F E]

theorem second_cube : ν₂ ^ 3 = 1 := by
  apply ContinuousMonoidHom.ext
  intro x
  have ht := telescoping g ν hdeg x
  have hi := second_invariant F E hdeg hres pi hpi g b hb hbreak χ hχ
  rw [hi (G x), hi x, ← pow_two, ← pow_succ] at ht
  rw [ContinuousMonoidHom.pow_apply]
  exact ht

theorem quotient_cube : ν ^ 3 = 1 := by
  apply ContinuousMonoidHom.ext
  intro x
  have ht := telescoping g χ hdeg x
  have hi := second_invariant F E hdeg hres pi hpi g b hb hbreak χ hχ
  have hc : ν₂ x ^ 3 = 1 := by
    rw [← ContinuousMonoidHom.pow_apply, second_cube F E hdeg hres pi hpi g b hb hbreak χ hχ]
    rfl
  have he (y : Eˣ) : ν (G y) = ν₂ y * ν y := by
    rw [quotient_apply g ν, div_mul_cancel]
  rw [he (G x), hi x, he x,
    show ν x * (ν₂ x * ν x) * (ν₂ x * (ν₂ x * ν x)) = ν₂ x ^ 3 * ν x ^ 3 by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl,
    hc, one_mul] at ht
  rw [ContinuousMonoidHom.pow_apply]
  exact ht

end Cubes

section Conductor

variable [CharP (ResidueField F) 3] (hp : ¬ 3 ∣ b)

include hp

/-- The leading variation z ↦ baz is onto, so the first conjugation
quotient has Swan exponent b. -/
theorem quotient_conductor : IsMultiplicativeConductor E ν (b + 1) := by
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro x hx
    rw [quotient_eq]
    apply hχ.trivial
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_div_eq_div_val,
      Units.coe_map, show 2 * b + 1 = b + 1 + b by omega]
    exact principal_quotient F E hdeg hres pi hpi g b hb hbreak (by omega) hx
  obtain ⟨a, ha0, ha⟩ := exists_digit F E hdeg hres pi hpi g b hb hbreak
  have hba : (b : ResidueField F) * a ≠ 0 :=
    mul_ne_zero (fun hz => hp ((CharP.cast_eq_zero_iff _ 3 b).mp hz)) ha0
  intro hvan
  apply hχ.not_trivialOnPredecessor
  intro x hx
  obtain ⟨t, ht⟩ := unit_digit F E hdeg hres pi hpi (2 * b) (by omega) x hx
  let z := t / ((b : ResidueField F) * a)
  let u := positiveUnitOfLattice E hb ⟨_, lift_mem F E pi hpi b z⟩
  have hu : (u.val : E) - 1 = T z * (pi : E) ^ b := by
    rw [show (u.val : E) = 1 + T z * (pi : E) ^ b from coe_positiveUnitOfLattice E hb _,
      add_sub_cancel_left]
  have hv := quotient_digit F E hdeg hres pi hpi g b hb hbreak a ha u.val u.property z
    (by rw [hu, sub_self]; simp)
  rw [show (b : ResidueField F) * a * z = t from mul_div_cancel₀ _ hba] at hv
  have he : χ x = χ (G u.val / u.val) := by
    apply equal_of_same_digit E b χ hχ (unitFiltration_le_unitGroup E _ hx)
      (quotient_unit g _) ht
    rw [Units.val_div_eq_div_val]
    exact hv
  rw [he, ← quotient_eq]
  exact hvan _ u.property

theorem quotient_ne_one : ν ≠ 1 := by
  intro he
  apply (quotient_conductor F E hdeg hres pi hpi g b hb hbreak χ hχ hp).not_trivialOnPredecessor
  intro x _
  rw [he]
  rfl

end Conductor

end GL3LLC.CyclicCubicQuotient
