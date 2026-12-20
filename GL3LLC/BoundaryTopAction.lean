import GL3LLC.BoundaryKappa
import GL3LLC.BoundaryNormResidues

/-!
# The correction on the half-depth unit layer

At m = 2h the element ϖ^h β has order h, so multiplication by base
integers gives representatives modulo the next layer. Its leading
coefficient in the parameter uniformizer is a/b. This converts the
quartic identity to the correction value on these representatives.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData ResidualCharThree StationaryLeadingTrace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)

local notation "ι" => algebraMap F A.E
local notation "ι₀" => algebraMap (ringOfIntegers F) (ringOfIntegers A.E)

private theorem residue_base (z : ringOfIntegers F) :
    residueMap A.E (ι₀ z) = A.resEquiv (residueMap F z) :=
  (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation F) (ValuativeRel.valuation A.E) z).symm

section Representatives

variable (h : ℕ) (hm : m = 2 * h) (hp : ¬ 3 ∣ m)
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))

include hm hϖ

/-- The scalar multiple of the parameter giving the half-depth layer. -/
theorem boundary_layer_order :
    ord A.E (ι ((ϖ : F) ^ h) * A.β) = ((h : ℤ) : WithTop ℤ) := by
  rw [ord_mul, ord_algebraMap, ramification_three F A.E A.degree A.res, ord_pow,
    ord_uniformizer F hϖ, A.beta_order, ← WithTop.coe_one, ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe]
  simp only [nsmul_eq_mul, mul_one]
  omega

theorem boundary_top_mem_lattice (z : ringOfIntegers F) :
    ι ((z : F) * (ϖ : F) ^ h) * A.β ∈ lattice A.E (h : ℤ) := by
  have hz : ι (z : F) ∈ lattice A.E 0 := (mem_lattice_zero_iff A.E).mpr (ι₀ z).property
  rw [map_mul, mul_assoc]
  simpa only [zero_add] using mul_mem_lattice A.E hz
    ((mem_lattice A.E).mpr (A.boundary_layer_order h hm ϖ hϖ).ge)

include hp in
/-- Every element of the half-depth layer is represented by one of the
base multiples, up to multiplication by a unit in the next layer. -/
theorem boundary_top_representative (u : A.Eˣ) (hu : u ∈ unitFiltration A.E h) :
    ∃ (z : ringOfIntegers F) (v : A.Eˣ), v ∈ unitFiltration A.E h ∧
      (v : A.E) = 1 + ι ((z : F) * (ϖ : F) ^ h) * A.β ∧
      u / v ∈ unitFiltration A.E (h + 1) := by
  have hh : 0 < h := by omega
  let p := ι ((ϖ : F) ^ h) * A.β
  have hop : ord A.E p = ((h : ℤ) : WithTop ℤ) := A.boundary_layer_order h hm ϖ hϖ
  have hp0 : p ≠ 0 := (ord_ne_top_iff A.E).mp (by rw [hop]; simp)
  have hx : ((u : A.E) - 1) / p ∈ lattice A.E 0 := by
    rw [div_mem_lattice_iff A.E p _ _ 0 hop, add_zero]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    exact (mem_unitFiltration_succ_iff_sub_mem_lattice A.E j u).mp hu
  let x : ringOfIntegers A.E := ⟨_, (mem_lattice_zero_iff A.E).mp hx⟩
  let z := teichmuller F (A.resEquiv.symm (residueMap A.E x))
  have hxz : (x : A.E) - ι (z : F) ∈ lattice A.E 1 := by
    apply (residueMap_eq_residueMap_iff A.E x (ι₀ z)).mp
    rw [A.residue_base, residueMap_teichmuller, RingEquiv.apply_symm_apply]
  let v := positiveUnitOfLattice A.E hh ⟨_, A.boundary_top_mem_lattice h hm ϖ hϖ z⟩
  have hv : (v.val : A.E) = 1 + ι ((z : F) * (ϖ : F) ^ h) * A.β :=
    coe_positiveUnitOfLattice A.E hh _
  refine ⟨z, v.val, v.property, hv, ?_⟩
  apply (div_mem_unitFiltration_iff_congruentAtDepth A.E _ _ _
    (unitFiltration_le_unitGroup A.E h hu) (unitFiltration_le_unitGroup A.E h v.property)).mpr
  rw [congruentAtDepth_iff_sub_mem_lattice, hv, map_mul, mul_assoc,
    sub_add_eq_sub_sub, Nat.cast_add, Nat.cast_one, add_comm (h : ℤ)]
  have ht := mul_mem_lattice A.E hxz ((mem_lattice A.E).mpr hop.ge)
  rwa [sub_mul, show (x : A.E) * p = (u : A.E) - 1 from div_mul_cancel₀ _ hp0] at ht

end Representatives

variable [CharZero F] [CharP (ResidueField F) 3]
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2 * h) (hp : ¬ 3 ∣ m) (hdiff : A.HasDifferent h)
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
  (k : ContinuousQuasiChar A.E) (hk : A.IsCorrection ψ hψ h a k)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hψ₀ hm hp hdiff ha hk in
/-- On the top layer of the conductor an arbitrary integral digit can
be replaced by the Teichmüller lift of its residue. -/
theorem correction_top_integral (x : ringOfIntegers A.E) (r : ResidueField F)
    (hx : residueMap A.E x = A.resEquiv r)
    (u : A.Eˣ) (hu : (u : A.E) = 1 + (x : A.E) * (A.pi : A.E) ^ h) :
    k u = absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0
      (r / (a * A.derivativeDigit h hdiff ^ 3)) := by
  letI := A.residue_three p₃
  have hh : 0 < h := by omega
  have htop : 3 * h - m = h := by omega
  let t := teichmuller F r
  have hpw : (A.pi : A.E) ^ h ∈ lattice A.E (h : ℤ) := by
    rw [mem_lattice, ord_pow, ord_uniformizer A.E A.uniformizer]
    simp
  have mem (v : ringOfIntegers A.E) : (v : A.E) * (A.pi : A.E) ^ h ∈ lattice A.E (h : ℤ) := by
    simpa only [zero_add] using
      mul_mem_lattice A.E ((mem_lattice_zero_iff A.E).mpr v.property) hpw
  have hut : u ∈ unitFiltration A.E h := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hu, add_sub_cancel_left]
    exact mem x
  let v := positiveUnitOfLattice A.E hh ⟨_, mem (ι₀ t)⟩
  have hv : (v.val : A.E) = 1 + ι (t : F) * (A.pi : A.E) ^ h :=
    coe_positiveUnitOfLattice A.E hh _
  have hclose : (x : A.E) - ι (t : F) ∈ lattice A.E 1 := by
    apply (residueMap_eq_residueMap_iff A.E x (ι₀ t)).mp
    rw [A.residue_base, residueMap_teichmuller, hx]
  have hdiv : u / v.val ∈ unitFiltration A.E (h+1) := by
    apply (div_mem_unitFiltration_iff_congruentAtDepth A.E _ _ _
      (unitFiltration_le_unitGroup A.E h hut) (unitFiltration_le_unitGroup A.E h v.property)).mpr
    rw [congruentAtDepth_iff_sub_mem_lattice, hu, hv, add_sub_add_left_eq_sub, ← sub_mul,
      Nat.cast_add, Nat.cast_one, add_comm (h : ℤ)]
    exact mul_mem_lattice A.E hclose hpw
  have hc := A.correction_conductor ψ hψ hψ₀ hp h hdiff (by omega) a ha k hk
  rw [htop] at hc
  have he := hc.trivial _ hdiv
  rw [map_div, div_eq_one] at he
  rw [he, A.correction_top_value ψ hψ hψ₀ hp h hdiff (by omega) a ha k hk r v.val
    (by rw [htop]; exact hv)]
  have hchar := CorrectionFieldJets.canonicalResidueCharacterCompatibility_of_cubic_totally_ramified
    F A.E A.degree A.res inferInstance inferInstance standardPsi0
    (r / (a * A.derivativeDigit h hdiff ^ 3))
  rw [← hchar]
  change _ = absoluteTraceAddCharThreeUnits (ResidueField A.E) standardPsi0
    (A.resEquiv (r / (a * A.derivativeDigit h hdiff ^ 3)))
  rw [map_div₀ A.resEquiv, map_mul A.resEquiv, map_pow A.resEquiv,
    derivativeDigit, RingEquiv.apply_symm_apply]

private theorem scaled_digit_identity {K : Type} [Field K] (z β π ρ p : K)
    (hπ : π ≠ 0) (hp : p ≠ 0) (h : ℕ) :
    z * p ^ h * β / π ^ h * (ρ / p) ^ h =
      z * (β * π ^ (2 * h)) * (ρ / π ^ 3) ^ h := by
  rw [div_pow, div_pow, pow_mul, pow_right_comm π 2 h, pow_right_comm π 3 h]
  field_simp

variable (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))

include hm hp hdiff hn hϖ in
/-- The top digit of zϖ^h β in the parameter uniformizer. The quotient
of the norm of that uniformizer by its cube has residue one. -/
theorem boundary_top_digit (z : ringOfIntegers F) :
    ∃ x : ringOfIntegers A.E,
      ι ((z : F) * (ϖ : F) ^ h) * A.β = (x : A.E) * (A.pi : A.E) ^ h ∧
      residueMap A.E x = A.resEquiv (residueMap F z * a / A.normPiDigit h ϖ hϖ) := by
  have hh : 0 < h := by omega
  have hpw : ord A.E ((A.pi : A.E) ^ h) = ((h : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer A.E A.uniformizer]
    simp
  have hx : ι ((z : F) * (ϖ : F) ^ h) * A.β / (A.pi : A.E) ^ h ∈ lattice A.E 0 := by
    rw [div_mem_lattice_iff A.E _ _ _ 0 hpw, add_zero]
    exact A.boundary_top_mem_lattice h hm ϖ hϖ z
  let x : ringOfIntegers A.E := ⟨_, (mem_lattice_zero_iff A.E).mp hx⟩
  refine ⟨x, (div_mul_cancel₀ _ (pow_ne_zero _ A.uniformizer.ne_zero)).symm, ?_⟩
  obtain ⟨q, hq, hq₀⟩ := A.norm_ratio_lift p₃ h hh hdiff A.normPi A.normPi_val
  have he : x * ι₀ (A.normPiRatio ϖ hϖ ^ h) = ι₀ (z * teichmuller F a) * q ^ h := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_mul, Subring.coe_pow, hq]
    change ι ((z : F) * (ϖ : F) ^ h) * A.β / (A.pi : A.E) ^ h *
      ι ((A.normPiRatio ϖ hϖ : F) ^ h) = ι ((z : F) * (teichmuller F a : F)) * _
    rw [normPiRatio_val, map_mul, map_pow, map_pow, map_div₀, map_mul, ← show
      A.β * (A.pi : A.E) ^ m = _ from hn, congrArg (fun n : ℕ => (A.pi : A.E) ^ n) hm]
    exact scaled_digit_identity _ _ _ _ _ A.uniformizer.ne_zero
      ((map_ne_zero_iff _ (algebraMap F A.E).injective).mpr hϖ.ne_zero) _
  have hr := congrArg (residueMap A.E) he
  rw [map_mul, map_mul, A.residue_base, A.residue_base, map_mul (residueMap F),
    residueMap_teichmuller, map_pow (residueMap A.E), hq₀, one_pow, mul_one] at hr
  rw [map_div₀ A.resEquiv, eq_div_iff
    ((map_ne_zero_iff _ A.resEquiv.injective).mpr (A.normPiDigit_ne_zero h ϖ hϖ))]
  exact hr

include hψ₀ hm hp hdiff ha hn hk hϖ

/-- The correction on the half-depth test element has the missing
linear coefficient C−y. -/
theorem boundary_top_action (C y : ResidueField F)
    (hact : a / (a * A.derivativeDigit h hdiff ^ 3 * A.normPiDigit h ϖ hϖ) = C - y)
    (z : ringOfIntegers F) (u : A.Eˣ)
    (hu : (u : A.E) = 1 + ι ((z : F) * (ϖ : F) ^ h) * A.β) :
    k u = absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0
      (residueMap F z * (C - y)) := by
  obtain ⟨x, hx, hr⟩ := A.boundary_top_digit h hm hp hdiff a hn ϖ hϖ z
  rw [hx] at hu
  rw [A.correction_top_integral ψ hψ hψ₀ h hm hp hdiff a ha k hk x _ hr u hu, ← hact]
  apply congrArg (absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0)
  rw [← mul_div_assoc, div_div, mul_comm (A.normPiDigit h ϖ hϖ)]

end GL3LLC.CubicParameter
