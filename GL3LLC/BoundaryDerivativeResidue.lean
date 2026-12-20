import GL3LLC.DepressedPolynomial
import GL3LLC.StrictCorrectionStability
import GL3LLC.StationaryCubicNormExpansion
import GL3LLC.StationaryNormUniformizerChoice
import GL3LLC.StationaryLeadingTrace

/-!
# The derivative residue at the boundary

For the normalized depressed parameter, the trace of ρ^h β² equals
−2sρ^h. We also evaluate this trace using the last trace-dual vector of
the uniformizer basis. Its integral multiplier reduces to a²D₀, giving
the derivative residue in `lem:boundary-field-correction`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData CubicTwistResidue StationaryLeadingTrace

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)

/-- Newton's second identity for the depressed cubic. -/
theorem depressed_trace_sq (hp : ¬ 3 ∣ m) (N s : F)
    (he : A.β ^ 3 + algebraMap F A.E s * A.β = algebraMap F A.E N) :
    Algebra.trace F A.E (A.β ^ 2) = -2 * s := by
  have hN := A.depressed_norm hp N s he 0
  have hN' := A.depressed_norm hp N s he 1
  simp only [map_zero, add_zero, mul_zero, zero_pow (by decide : 3 ≠ 0)] at hN
  rw [map_one, add_comm A.β, StationaryCubicNormExpansion.norm_one_add_cubic
    F A.E A.degree (by norm_num), A.depressed_trace hp N s he, hN] at hN'
  linear_combination -2 * hN'

/-- The norm ratio is an integral lift of one. -/
theorem norm_ratio_lift (hchar : residueCharacteristic F = 3)
    (h : ℕ) (hh : 0 < h) (hdiff : A.HasDifferent h)
    (ρ : ringOfIntegers F) (hnorm : (ρ : F) = Algebra.norm F (A.pi : A.E)) :
    ∃ u : ringOfIntegers A.E, (u : A.E) = algebraMap F A.E (ρ : F) / (A.pi : A.E) ^ 3 ∧
      residueMap A.E u = 1 := by
  have hclose : algebraMap F A.E (ρ : F) / (A.pi : A.E) ^ 3 - 1 ∈ lattice A.E 1 := by
    rw [hnorm]
    exact lattice_antitone A.E (by omega : (1 : ℤ) ≤ h)
      (StationaryNormUniformizerChoice.norm_uniformizer_relative_error_mem_lattice
        F A.E A.degree A.res hchar (by norm_num) A.pi A.uniformizer h hdiff)
  have hu := add_mem_lattice A.E (lattice_antitone A.E (by decide : (0 : ℤ) ≤ 1) hclose)
    (show (1 : A.E) ∈ lattice A.E 0 by simp)
  rw [sub_add_cancel] at hu
  let u : ringOfIntegers A.E := ⟨_, (mem_lattice_zero_iff A.E).mp hu⟩
  refine ⟨u, rfl, ?_⟩
  rw [← map_one (residueMap A.E), residueMap_eq_residueMap_iff]
  exact hclose

/-- The trace on the last nontrivial layer, expressed without choosing
a residue character. -/
theorem leading_trace_residue (h : ℕ) (hdiff : A.HasDifferent h)
    (v : ringOfIntegers A.E) (u : ringOfIntegers F)
    (ht : Algebra.trace F A.E ((v : A.E) / (A.pi : A.E) ^ h) = (u : F)) :
    leadingDerivativeResidue F A.E h A.pi A.uniformizer hdiff * residueMap A.E v =
      A.resEquiv (residueMap F u) := by
  let d := Polynomial.aeval (A.pi : A.E) (Polynomial.derivative (minpoly F (A.pi : A.E)))
  have hd : d ≠ 0 := CubicDifferent.field_minpoly_derivative_ne_zero F A.E _
  let x := normalizedDerivativeIntegral F A.E h A.pi A.uniformizer hdiff * v
  let b := teichmuller F (A.resEquiv.symm (residueMap A.E x))
  have hb : residueMap A.E x = A.resEquiv (residueMap F b) := by
    unfold b
    rw [residueMap_teichmuller, RingEquiv.apply_symm_apply]
  have htr := trace_dual_generator_mul_sub_lift_mem F A.E A.degree
    (ramification_three F A.E A.degree A.res) A.res h A.pi A.uniformizer hdiff x b hb
  have hmul : (x : A.E) * ((A.pi : A.E) ^ 2 / d) = (v : A.E) / (A.pi : A.E) ^ h := by
    change d / (A.pi : A.E) ^ (h + 2) * (v : A.E) * _ = _
    rw [pow_add]
    field_simp [hd, A.uniformizer.ne_zero]
  change Algebra.trace F A.E ((x : A.E) * ((A.pi : A.E) ^ 2 / d)) - (b : F) ∈
    lattice F 1 at htr
  rw [hmul, ht] at htr
  rw [(residueMap_eq_residueMap_iff F u b).mpr htr, ← hb, map_mul]
  rfl

/-- The boundary formula D₀ = s̄/a², with s̄ computed using the norm
of the chosen uniformizer. -/
theorem boundary_derivative_residue (hchar : residueCharacteristic F = 3)
    (h : ℕ) (hh : 0 < h) (hm : m = 2 * h) (hp : ¬ 3 ∣ m)
    (hdiff : A.HasDifferent h) (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
    (N s : F) (he : A.β ^ 3 + algebraMap F A.E s * A.β = algebraMap F A.E N)
    (hs : ord F s = ((-(h : ℤ)) : WithTop ℤ))
    (ρ : ringOfIntegers F) (hρ : (ValuativeRel.valuation F).IsUniformizer (ρ : F))
    (hnorm : (ρ : F) = Algebra.norm F (A.pi : A.E)) :
    leadingDerivativeResidue F A.E h A.pi A.uniformizer hdiff =
      A.resEquiv (residueMap F (leadingUnit F ρ hρ h s hs) / a ^ 2) := by
  obtain ⟨q, hq, hq₀⟩ := A.norm_ratio_lift hchar h hh hdiff ρ hnorm
  let v := teichmuller A.E (A.resEquiv a) ^ 2 * q ^ h
  let u := leadingUnit F ρ hρ h s hs
  have hv : (v : A.E) / (A.pi : A.E) ^ h =
      (ρ : F) ^ h • A.β ^ 2 := by
    have hb : (teichmuller A.E (A.resEquiv a) : A.E) =
        A.β * (A.pi : A.E) ^ m := (A.teich_base hchar a).symm.trans hn.symm
    rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_pow, hb, hq, div_pow,
      congrArg (fun n : ℕ => (A.pi : A.E) ^ n) hm, pow_mul,
      pow_right_comm (A.pi : A.E) 2 h, pow_right_comm (A.pi : A.E) 3 h,
      Algebra.smul_def, map_pow]
    field_simp [A.uniformizer.ne_zero]
  have ht : Algebra.trace F A.E ((v : A.E) / (A.pi : A.E) ^ h) =
      ((-2 * u : ringOfIntegers F) : F) := by
    rw [hv, map_smul, smul_eq_mul, A.depressed_trace_sq hp N s he,
      Subring.coe_mul, Subring.coe_neg, show ((2 : ringOfIntegers F) : F) = 2 by norm_cast]
    change _ = -2 * (s * (ρ : F) ^ h)
    ring
  have hneg : (-2 : ResidueField F) = 1 := by
    have hthree : (3 : ResidueField F) = 0 := by
      rw [← Nat.cast_three, ringChar.spec]
      change residueCharacteristic F ∣ 3
      rw [hchar]
    linear_combination -hthree
  have hr := A.leading_trace_residue h hdiff v (-2 * u) ht
  simp only [v, map_mul, map_neg, map_ofNat, hneg, one_mul, map_pow,
    residueMap_teichmuller, hq₀, one_pow, mul_one] at hr
  rw [map_div₀, map_pow, eq_div_iff
    (pow_ne_zero _ ((map_ne_zero_iff _ A.resEquiv.injective).mpr ha))]
  exact hr

end GL3LLC.CubicParameter
