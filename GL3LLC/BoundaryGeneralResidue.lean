import GL3LLC.BoundaryGeneralCube
import GL3LLC.BoundaryNormResidues

/-!
# The boundary ratio for a parameter with general trace

The scaled trace square vanishes in the residue field. This recovers
the second coefficient from the derivative residue without imposing
a depressed equation, and determines the cube phase throughout the
boundary parameter changes.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicTwistResidue CubicResidueData ResidualCharThree

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {m : ℕ} (A : CubicParameter F m) (h : ℕ) (hm : m = 2 * h) (hp : ¬ 3 ∣ m)
  (hdiff : A.HasDifferent h) (e : ℤ) (he : ord F (3 : F) = (e : WithTop ℤ))
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hm hp hdiff

theorem scaled_trace_sq_mem :
    (A.normPi : F) ^ h * A.tr ^ 2 ∈ lattice F 1 := by
  have ht := A.boundary_trace_mem h hm hp hdiff
  have hpw : (A.normPi : F) ^ h ∈ lattice F (h : ℤ) := by
    rw [mem_lattice, ord_pow, ord_uniformizer F A.normPi_uniformizer]
    simp
  rw [pow_two]
  exact lattice_antitone F (by omega) (mul_mem_lattice F hpw (mul_mem_lattice F ht ht))

include hn

/-- The leading digit of the second coefficient in the norm uniformizer
is a² times the derivative digit. -/
theorem boundary_general_second_digit (hs : ord F A.second = ((-(h : ℤ) : ℤ) : WithTop ℤ)) :
    residueMap F (leadingUnit F A.normPi A.normPi_uniformizer h A.second hs) =
      A.derivativeDigit h hdiff * a ^ 2 := by
  obtain ⟨q, hq, hq₀⟩ := A.norm_ratio_lift p₃ h (by omega) hdiff A.normPi A.normPi_val
  let v := teichmuller A.E (A.resEquiv a) ^ 2 * q ^ h
  let u := leadingUnit F A.normPi A.normPi_uniformizer h A.second hs
  have hv : (v : A.E) / (A.pi : A.E) ^ h = (A.normPi : F) ^ h • A.β ^ 2 := by
    have hb : (teichmuller A.E (A.resEquiv a) : A.E) =
        A.β * (A.pi : A.E) ^ m := (A.teich_base p₃ a).symm.trans hn.symm
    rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_pow, hb, hq, div_pow,
      congrArg (fun n : ℕ => (A.pi : A.E) ^ n) hm, pow_mul,
      pow_right_comm (A.pi : A.E) 2 h, pow_right_comm (A.pi : A.E) 3 h,
      Algebra.smul_def, map_pow]
    field_simp [A.uniformizer.ne_zero]
  have hsq := A.scaled_trace_sq_mem h hm hp hdiff
  let δ : ringOfIntegers F := ⟨_, (mem_lattice_zero_iff F).mp
    (lattice_antitone F (by decide : (0 : ℤ) ≤ 1) hsq)⟩
  have hδ : residueMap F δ = 0 := (residueMap_eq_zero_iff F δ).mpr hsq
  have ht : Algebra.trace F A.E ((v : A.E) / (A.pi : A.E) ^ h) =
      ((δ - 2 * u : ringOfIntegers F) : F) := by
    change _ = (δ : F) - ((2 * u : ringOfIntegers F) : F)
    rw [hv, map_smul, smul_eq_mul, A.trace_sq hp,
      Subring.coe_mul, show ((2 : ringOfIntegers F) : F) = 2 by norm_cast]
    change _ = (A.normPi : F) ^ h * A.tr ^ 2 - 2 * (A.second * (A.normPi : F) ^ h)
    ring
  have hneg : (-2 : ResidueField F) = 1 := by
    have hthree : (3 : ResidueField F) = 0 := CharP.cast_eq_zero _ 3
    linear_combination -hthree
  have hr := A.leading_trace_residue h hdiff v (δ - 2 * u) ht
  simp only [v, map_sub, map_mul, map_ofNat, hδ, zero_sub, ← neg_mul, hneg, one_mul,
    map_pow, residueMap_teichmuller, hq₀, one_pow, mul_one] at hr
  apply A.resEquiv.injective
  rw [map_mul, map_pow, derivativeDigit, RingEquiv.apply_symm_apply]
  exact hr.symm

include he ha

/-- In every normalized parameter field the residue controlling the
cube is r = a D₀², even when the trace is nonzero. -/
theorem boundary_general_ratio :
    ∃ t : ringOfIntegers F, (t : F) = A.second ^ 2 / A.N ∧
      residueMap F t = a * A.derivativeDigit h hdiff ^ 2 := by
  have hs := A.second_exact hp h hdiff p₃ e he hm
  let u := leadingUnit F A.normPi A.normPi_uniformizer h A.second hs
  obtain ⟨t, ht, hr⟩ := exists_boundary_ratio h hm A.N A.second A.norm_order
    A.normPi A.normPi_uniformizer u rfl
  have hN : leadingUnit F A.normPi A.normPi_uniformizer m A.N A.norm_order =
      teichmuller F a ^ 3 := by
    apply Subtype.ext
    rw [Subring.coe_pow]
    exact A.normalized_norm a hn
  refine ⟨t, ht, ?_⟩
  rw [hr, hN, map_pow, residueMap_teichmuller,
    A.boundary_general_second_digit h hm hp hdiff a hn hs]
  field_simp

variable (γ : A.Eˣ) (hγ : (γ : A.E) = A.β) (n : Fˣ) (hnorm : (n : F) = A.N)
  (ψ : LocalAddCharData F) (hψ₀ : NormalizedPsi F ψ)

include hγ hnorm hψ₀

local notation "ιˣ" => Units.map (RingHom.toMonoidHom (algebraMap F A.E))

/-- The cube phase in terms of the two normalized leading coefficients. -/
theorem boundary_normalized_cube_phase :
    γ ^ 3 / ιˣ n ∈ unitFiltration A.E h ∧
    ψ.character (Algebra.trace F A.E (A.β * (((γ ^ 3 / ιˣ n : A.Eˣ) : A.E) - 1))) =
      absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0
        (-(a * A.derivativeDigit h hdiff ^ 2)) :=
  A.boundary_general_cube_phase h hm hp hdiff e he γ hγ n hnorm ψ hψ₀ _
    (A.boundary_general_ratio h hm hp hdiff e he a ha hn)

end GL3LLC.CubicParameter
