import GL3LLC.BoundaryCubePhase
import GL3LLC.DepressedBounds

/-!
# The cube phase for a general boundary parameter

The trace term in the cubic equation contributes only beyond the
half-depth layer. Newton's second identity and the trace bound then
give the same residue phase as in the trace-zero case.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData ResidualCharThree

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)

local notation "ι" => algebraMap F A.E
local notation "ιˣ" => Units.map (RingHom.toMonoidHom (algebraMap F A.E))

/-- Newton's second identity. Reducing β²f'(β) by the cubic equation
places the trace in its quadratic coefficient. -/
theorem trace_sq (hp : ¬ 3 ∣ m) :
    Algebra.trace F A.E (A.β ^ 2) = A.tr ^ 2 - 2 * A.second := by
  let c : Fin 3 → F := ![A.tr * A.N, 3 * A.N - A.tr * A.second, A.tr ^ 2 - 2 * A.second]
  have hc : (∑ i, c i • A.β ^ i.val) =
      A.β ^ 2 * Polynomial.aeval A.β (Polynomial.derivative (minpoly F A.β)) := by
    rw [Fin.sum_univ_three, A.derivative_eval hp]
    change (A.tr * A.N) • A.β ^ 0 + (3 * A.N - A.tr * A.second) • A.β ^ 1 +
      (A.tr ^ 2 - 2 * A.second) • A.β ^ 2 = _
    simp only [Algebra.smul_def, map_mul, map_sub, map_ofNat, map_pow, tr, N]
    linear_combination -(3 * A.β + ι (Algebra.trace F A.E A.β)) * A.cubic_relation hp
  have ht := MinimalCubicDerivative.trace_div_derivative F A.E A.degree A.β (A.minimal hp).1 c
  rw [hc, mul_div_cancel_right₀ _ (CubicDifferent.field_minpoly_derivative_ne_zero F A.E _)] at ht
  exact ht

variable [CharP (ResidueField F) 3] (h : ℕ) (hm : m = 2 * h) (hp : ¬ 3 ∣ m)
  (hdiff : A.HasDifferent h) (e : ℤ) (he : ord F (3 : F) = (e : WithTop ℤ))

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hm hp hdiff

/-- The trace bound on the base field at the boundary. -/
theorem boundary_trace_mem : A.tr ∈ lattice F ((3 - (h : ℤ)) / 3) := by
  have hb := A.trace_bound hp h hdiff p₃ hm.le
  by_cases hzero : A.tr = 0
  · simp [hzero]
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hzero)
  rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res, ← hd,
    ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul, adaptedDepth] at hb
  rw [mem_lattice, ← hd, WithTop.coe_le_coe]
  omega

omit hm hp hdiff [CharZero F] in
private theorem normalized_at_one (ψ : LocalAddCharData F) (hψ₀ : NormalizedPsi F ψ)
    (x : F) (hx : x ∈ lattice F 1) : ψ.character x = 1 := by
  let u : ringOfIntegers F := ⟨x, (mem_lattice_zero_iff F).mp
    (lattice_antitone F (by decide : (0 : ℤ) ≤ 1) hx)⟩
  apply Units.ext
  change (ψ.character (u : F) : ℂ) = 1
  rw [hψ₀, (residueMap_eq_zero_iff F u).mpr hx, AddChar.map_zero_eq_one]

include he in
/-- The additive multiplier on the trace has cube one. -/
theorem boundary_trace_cube (hsmall : (h : ℤ) < 3 * e)
    (ψ : LocalAddCharData F) (hψ₀ : NormalizedPsi F ψ) : ψ.character A.tr ^ 3 = 1 := by
  have ht := A.boundary_trace_mem h hm hp hdiff
  have h3 : (3 : F) ∈ lattice F e := (mem_lattice F).mpr he.ge
  have hv := normalized_at_one ψ hψ₀ (3 * A.tr)
    (lattice_antitone F (by omega) (mul_mem_lattice F h3 ht))
  rw [show (3 : F) * A.tr = A.tr + A.tr + A.tr by ring, ContinuousAddChar.map_add_eq_mul,
    ContinuousAddChar.map_add_eq_mul, ← pow_two, ← pow_succ] at hv
  exact hv

variable (γ : A.Eˣ) (hγ : (γ : A.E) = A.β) (n : Fˣ) (hn : (n : F) = A.N)

include hγ hn in
omit hm hdiff [CharZero F] [CharP (ResidueField F) 3] in
private theorem general_cube_displacement :
    ((γ ^ 3 / ιˣ n : A.Eˣ) : A.E) - 1 = ι (-(A.second / A.N)) * A.β +
      ι A.tr * A.β ^ 2 / ι A.N := by
  have hne : ι A.N ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F A.E).injective).mpr (hn ▸ n.ne_zero)
  rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.coe_map, hγ, hn]
  change A.β ^ 3 / ι A.N - 1 = _
  rw [div_sub_one hne, map_neg, map_div₀]
  field_simp
  linear_combination A.cubic_relation hp

/-- The trace term of the cubic equation lies one layer deeper than
the term from the linear coefficient. -/
theorem general_cube_trace_error :
    ι A.tr * A.β ^ 2 / ι A.N ∈ lattice A.E ((h : ℤ) + 1) := by
  have ht := A.trace_bound hp h hdiff p₃ hm.le
  have hsq : A.β ^ 2 ∈ lattice A.E (-2 * (m : ℤ)) := by
    rw [mem_lattice, ord_pow, A.beta_order, ← WithTop.coe_nsmul, WithTop.coe_le_coe,
      nsmul_eq_mul]
    omega
  have ho : ord A.E (ι A.N) = ((-3 * (m : ℤ) : ℤ) : WithTop ℤ) := by
    have hN : ord F A.N = ((-(m : ℤ) : ℤ) : WithTop ℤ) := A.norm_order
    rw [ord_algebraMap, hN, ramification_three F A.E A.degree A.res,
      ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul]
    omega
  rw [div_mem_lattice_iff A.E _ _ _ _ ho]
  exact lattice_antitone A.E (by unfold adaptedDepth; omega) (mul_mem_lattice A.E ht hsq)

include he

/-- The scalar multiplying β in the cube displacement. -/
theorem general_cube_scalar :
    -(A.second / A.N) ∈ lattice F (h : ℤ) := by
  apply neg_mem_lattice
  rw [div_mem_lattice_iff F _ _ (-(m : ℤ)) _ A.norm_order, mem_lattice,
    A.second_exact hp h hdiff p₃ e he hm, WithTop.coe_le_coe]
  omega

include hγ hn

theorem boundary_general_cube_mem : γ ^ 3 / ιˣ n ∈ unitFiltration A.E h := by
  have hh : 0 < h := by omega
  have hq := A.general_cube_scalar h hm hp hdiff e he
  have ht : ι (-(A.second / A.N)) ∈ lattice A.E (3 * (h : ℤ)) := by
    rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res]
    have hle := nsmul_le_nsmul_right ((mem_lattice F).mp hq) 3
    rw [← WithTop.coe_nsmul] at hle
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hle
  have hβ : A.β ∈ lattice A.E (-(m : ℤ)) := (mem_lattice A.E).mpr A.order.ge
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice,
    A.general_cube_displacement hp γ hγ n hn]
  exact add_mem_lattice A.E (lattice_antitone A.E (by omega) (mul_mem_lattice A.E ht hβ))
    (lattice_antitone A.E (by omega) (A.general_cube_trace_error _ hm hp hdiff))

/-- After taking the trace, both the omitted term of the cubic equation
and the trace square in Newton's identity have positive depth. -/
theorem boundary_general_trace_residue :
    Algebra.trace F A.E (A.β * (((γ ^ 3 / ιˣ n : A.Eˣ) : A.E) - 1)) -
      2 * (A.second ^ 2 / A.N) ∈ lattice F 1 := by
  have hβ : A.β ∈ lattice A.E (-(m : ℤ)) := (mem_lattice A.E).mpr A.order.ge
  have hδ := A.general_cube_trace_error h hm hp hdiff
  have htrace := NonGaloisTraceLattice.trace_mem_lattice_floor_of_separable F A.E A.res
    A.pi A.uniformizer ((h : ℤ) + 2) hdiff (mul_mem_lattice A.E hβ hδ)
  rw [ramification_three F A.E A.degree A.res, Nat.cast_ofNat,
    show (-(m : ℤ) + ((h : ℤ) + 1) + ((h : ℤ) + 2)) / 3 = 1 by omega] at htrace
  have ht := A.boundary_trace_mem h hm hp hdiff
  have hsq : -(A.second / A.N) * A.tr ^ 2 ∈ lattice F 1 := by
    rw [pow_two]
    exact lattice_antitone F (by omega)
      (mul_mem_lattice F (A.general_cube_scalar h hm hp hdiff e he) (mul_mem_lattice F ht ht))
  rw [A.general_cube_displacement hp γ hγ n hn, mul_add, map_add,
    mul_left_comm A.β, ← pow_two, ← Algebra.smul_def, map_smul, smul_eq_mul, A.trace_sq hp]
  convert add_mem_lattice F hsq htrace using 1
  ring

variable (ψ : LocalAddCharData F) (hψ₀ : NormalizedPsi F ψ)
  (r : ResidueField F) (hr : ∃ t : ringOfIntegers F,
    (t : F) = A.second ^ 2 / A.N ∧ residueMap F t = r)

include hψ₀ hr

/-- The trace phase on the quotient of the cube by its norm, without
a trace-zero assumption on the parameter. -/
theorem boundary_general_cube_phase :
    γ ^ 3 / ιˣ n ∈ unitFiltration A.E h ∧
    ψ.character (Algebra.trace F A.E (A.β * (((γ ^ 3 / ιˣ n : A.Eˣ) : A.E) - 1))) =
      absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (-r) := by
  refine ⟨A.boundary_general_cube_mem h hm hp hdiff e he γ hγ n hn, ?_⟩
  have hv := normalized_at_one ψ hψ₀ _
    (A.boundary_general_trace_residue h hm hp hdiff e he γ hγ n hn)
  obtain ⟨t, ht, hr⟩ := hr
  have ht' : 2 * (A.second ^ 2 / A.N) = ((2 * t : ringOfIntegers F) : F) := by
    rw [Subring.coe_mul, ht, show ((2 : ringOfIntegers F) : F) = 2 by norm_cast]
  have h2 : (2 : ResidueField F) = -1 := by
    have h3 : (3 : ResidueField F) = 0 := CharP.cast_eq_zero _ 3
    linear_combination h3
  have hadd := ψ.character.map_add_eq_mul
    (Algebra.trace F A.E (A.β * (((γ ^ 3 / ιˣ n : A.Eˣ) : A.E) - 1)) -
      2 * (A.second ^ 2 / A.N)) (2 * (A.second ^ 2 / A.N))
  rw [sub_add_cancel, hv, one_mul, ht'] at hadd
  rw [hadd]
  apply Units.ext
  rw [hψ₀, map_mul, map_ofNat, h2, hr, neg_one_mul]
  rfl

/-- Transfer the cube phase to the prescribed principal character. -/
theorem boundary_general_cube_principal (χ : unitFiltration A.E 1 →* ℂˣ)
    (hχ : ∀ u : A.Eˣ, u ∈ unitFiltration A.E h → ∀ hu : u ∈ unitFiltration A.E 1,
      χ ⟨u, hu⟩ = ψ.character (Algebra.trace F A.E (A.β * ((u : A.E) - 1))))
    (hu : γ ^ 3 / ιˣ n ∈ unitFiltration A.E 1) :
    χ ⟨γ ^ 3 / ιˣ n, hu⟩ = absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (-r) := by
  obtain ⟨hmemb, hv⟩ := A.boundary_general_cube_phase h hm hp hdiff e he γ hγ n hn ψ hψ₀ r hr
  exact (hχ _ hmemb hu).trans hv

theorem boundary_general_cube_character (ξ : ContinuousQuasiChar A.E)
    (hξ : ∀ u : A.Eˣ, u ∈ unitFiltration A.E h →
      ξ u = ψ.character (Algebra.trace F A.E (A.β * ((u : A.E) - 1)))) :
    ξ γ ^ 3 = ξ (ιˣ n) * absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (-r) := by
  obtain ⟨hmemb, hv⟩ := A.boundary_general_cube_phase h hm hp hdiff e he γ hγ n hn ψ hψ₀ r hr
  have hval := (hξ _ hmemb).trans hv
  rwa [map_div, map_pow, div_eq_iff_eq_mul, mul_comm] at hval

end GL3LLC.CubicParameter
