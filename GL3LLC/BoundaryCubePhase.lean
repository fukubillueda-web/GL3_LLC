import GL3LLC.BoundaryDerivativeResidue
import GL3LLC.StrictResidueCharacter

/-!
# Cube phases at the boundary

The depressed equation puts the quotient of the parameter cube by its
constant term on the half-depth unit layer. Newton's second identity
then evaluates its trace phase. The same calculation applies to the
original and the perturbed parameter, including the pure cubic case.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData ResidualCharThree

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m) (N s : F)
  (he : A.β ^ 3 + algebraMap F A.E s * A.β = algebraMap F A.E N)
  (hN : ord F N = ((-(m : ℤ) : ℤ) : WithTop ℤ))
  (hs : s = 0 ∨ ord F s = ((-(h : ℤ) : ℤ) : WithTop ℤ))
  (γ : A.Eˣ) (hγ : (γ : A.E) = A.β) (n : Fˣ) (hn : (n : F) = N)

local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap F A.E))

omit [CharZero F] in
include hm hN hs in
/-- The residue used in the cube phase always has an integral representative. -/
theorem boundary_ratio_integral : s ^ 2 / N ∈ ringOfIntegers F := by
  rw [← mem_lattice_zero_iff, div_mem_lattice_iff F N _ _ 0 hN]
  rcases hs with rfl | hs
  · simp
  · rw [pow_two, mem_lattice, ord_mul, hs, ← WithTop.coe_add, WithTop.coe_le_coe]
    omega

omit [CharZero F] in
include he hγ hn in
private theorem boundary_cube_displacement :
    ((γ ^ 3 / ι n : A.Eˣ) : A.E) - 1 = algebraMap F A.E (-(s / N)) * A.β := by
  have hne : algebraMap F A.E N ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F A.E).injective).mpr (hn ▸ n.ne_zero)
  rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.coe_map, hγ, hn]
  change A.β ^ 3 / algebraMap F A.E N - 1 = _
  rw [div_sub_one hne, map_neg, map_div₀]
  field_simp
  linear_combination he

include hm hp he hN hs hγ hn

omit [CharZero F] in
/-- The quotient is a principal unit of depth `h`. -/
theorem boundary_cube_mem : γ ^ 3 / ι n ∈ unitFiltration A.E h := by
  have hh : 0 < h := by omega
  have hs' : s ∈ lattice F (-(h : ℤ)) := by
    rcases hs with rfl | hs
    · simp
    · exact (mem_lattice F).mpr hs.ge
  have hq : -(s / N) ∈ lattice F (h : ℤ) := by
    apply neg_mem_lattice
    rw [div_mem_lattice_iff F N _ _ _ hN, show -(m : ℤ) + h = -(h : ℤ) by omega]
    exact hs'
  have ht : algebraMap F A.E (-(s / N)) ∈ lattice A.E (3 * (h : ℤ)) := by
    rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res]
    have hle := nsmul_le_nsmul_right ((mem_lattice F).mp hq) 3
    rw [← WithTop.coe_nsmul] at hle
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hle
  have hβ : A.β ∈ lattice A.E (-(m : ℤ)) := (mem_lattice A.E).mpr A.order.ge
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice,
    A.boundary_cube_displacement N s he γ hγ n hn]
  exact lattice_antitone A.E (by omega) (mul_mem_lattice A.E ht hβ)

variable [CharP (ResidueField F) 3] (ψ : LocalAddCharData F) (hψ₀ : NormalizedPsi F ψ)
  (r : ResidueField F) (hr : ∃ t : ringOfIntegers F, (t : F) = s ^ 2 / N ∧ residueMap F t = r)

include hψ₀ hr

/-- The additive phase is the absolute-trace character of minus the
reduction of `s²/N`. -/
theorem boundary_cube_phase :
    γ ^ 3 / ι n ∈ unitFiltration A.E h ∧
    ψ.character (Algebra.trace F A.E (A.β * (((γ ^ 3 / ι n : A.Eˣ) : A.E) - 1))) =
      absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (-r) := by
  refine ⟨A.boundary_cube_mem h hm hp N s he hN hs γ hγ n hn, ?_⟩
  obtain ⟨t, ht, hr⟩ := hr
  have htrace : Algebra.trace F A.E (A.β * (((γ ^ 3 / ι n : A.Eˣ) : A.E) - 1)) =
      ((2 * t : ringOfIntegers F) : F) := by
    rw [A.boundary_cube_displacement N s he γ hγ n hn, mul_left_comm, ← pow_two,
      ← Algebra.smul_def, map_smul, smul_eq_mul, A.depressed_trace_sq hp N s he,
      Subring.coe_mul, ht, show ((2 : ringOfIntegers F) : F) = 2 by norm_cast]
    ring
  have h2 : (2 : ResidueField F) = -1 := by
    have h3 : (3 : ResidueField F) = 0 := CharP.cast_eq_zero _ 3
    linear_combination h3
  rw [htrace]
  apply Units.ext
  rw [hψ₀, map_mul, map_ofNat, h2, hr, neg_one_mul]
  rfl

/-- Evaluate any principal character satisfying the required restriction
on the half-depth layer. -/
theorem boundary_cube_principal (χ : unitFiltration A.E 1 →* ℂˣ)
    (hχ : ∀ u : A.Eˣ, u ∈ unitFiltration A.E h → ∀ hu : u ∈ unitFiltration A.E 1,
      χ ⟨u, hu⟩ = ψ.character (Algebra.trace F A.E (A.β * ((u : A.E) - 1))))
    (hu : γ ^ 3 / ι n ∈ unitFiltration A.E 1) :
    χ ⟨γ ^ 3 / ι n, hu⟩ = absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (-r) := by
  obtain ⟨hmemb, hv⟩ := A.boundary_cube_phase h hm hp N s he hN hs γ hγ n hn ψ hψ₀ r hr
  exact (hχ _ hmemb hu).trans hv

/-- For a full character, recover its cube from the base value and the
principal-unit phase. -/
theorem boundary_cube_character (ξ : ContinuousQuasiChar A.E)
    (hξ : ∀ u : A.Eˣ, u ∈ unitFiltration A.E h →
      ξ u = ψ.character (Algebra.trace F A.E (A.β * ((u : A.E) - 1)))) :
    ξ γ ^ 3 = ξ (ι n) * absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (-r) := by
  obtain ⟨hmemb, hv⟩ := A.boundary_cube_phase h hm hp N s he hN hs γ hγ n hn ψ hψ₀ r hr
  have hval := (hξ _ hmemb).trans hv
  rwa [map_div, map_pow, div_eq_iff_eq_mul, mul_comm] at hval

end GL3LLC.CubicParameter
