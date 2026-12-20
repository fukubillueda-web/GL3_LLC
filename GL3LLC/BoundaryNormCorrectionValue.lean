import GL3LLC.BoundaryLinear

/-!
# Correction at the norm of the initial uniformizer

For a normalized depressed parameter the principal unit β³/N has
top-layer coefficient −D₀ in the parameter uniformizer. Its correction
value equals the m-th power of the correction at ρ = Nm(π).
Since m = 2h is prime to three, the value at ρ follows on cube roots
of unity. This gives the final auxiliary identity in
`lem:boundary-field-correction`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData CubicTwistResidue ResidualCharThree LocalCorrectionCharacter

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2 * h) (hp : ¬ 3 ∣ m) (hdiff : A.HasDifferent h)
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
  (k : ContinuousQuasiChar A.E) (hk : A.IsCorrection ψ hψ h a k)

local notation "p₃" => ringChar.eq (ResidueField F) 3
local notation "ι" => algebraMap F A.E
local notation "ρ" => unitGroupUniformizerUnit F A.normPi A.normPi_uniformizer
local notation "Ψ" => absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0

include hk in
/-- The canonical correction is trivial on all cubes, including those
outside the unit group. -/
theorem correction_cube (u : A.Eˣ) : k u ^ 3 = 1 := by
  letI := A.char_zero
  letI := A.residue_three p₃
  obtain ⟨e, he, h3F, h3, hprec, hP, hc, p, hu, W, D, _, _, _, hn', ht, hH, ho, rfl⟩ := hk
  have hcub := unitGroupCorrectionCharacter_cube_one A.E (3 * e) (by omega) h3 A.pi A.uniformizer
    (absoluteTraceAddCharThreeUnits (ResidueField A.E) standardPsi0) _ _ hn' ht hH ho
    (unitGroupUnitPart A.E A.pi A.uniformizer u)
  rw [map_pow] at hcub
  exact hcub

private theorem recover_norm_value {K : Type} [Field K] (P : AddChar K ℂˣ)
    (r : K) (q : ℂˣ) (hq : q ^ 3 = 1) (hm : m = 2 * h) (hp : ¬ 3 ∣ m)
    (hv : q ^ m = P (-(1 / r))) : q = P ((h : K) / r) := by
  have hd : 3 ∣ m * h + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    rcases show h % 3 = 1 ∨ h % 3 = 2 by omega with ht | ht <;> rw [ht] <;> omega
  obtain ⟨n, he⟩ := hd
  have hz : q ^ (m * h + 1) = 1 := by rw [he, pow_mul, hq, one_pow]
  rw [pow_succ, pow_mul, hv, AddChar.map_neg_eq_inv, inv_pow,
    inv_mul_eq_one, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_div_assoc, mul_one] at hz
  exact hz.symm

variable (N s : F) (he : A.Depressed N s) (hs : ord F s = ((-(h : ℤ) : ℤ) : WithTop ℤ))

include hm hp he hs hn ha in
/-- In the norm uniformizer ρ, the scalar multiplying β in β³/N − 1
is zρ^h. The norm identity gives z[a]³ = −sρ^h. -/
private theorem norm_cube_digit :
    ∃ z : ringOfIntegers F,
      (z : F) * (A.normPi : F) ^ h = -(s / N) ∧
      residueMap F z = -(A.derivativeDigit h hdiff / a) := by
  have hN : ord F N = ((-(m : ℤ) : ℤ) : WithTop ℤ) := A.depressed_norm_order hp N s he
  have hρ : ord F ((A.normPi : F) ^ h) = ((h : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer F A.normPi_uniformizer]
    simp
  have ht : -(s / N) / (A.normPi : F) ^ h ∈ lattice F 0 := by
    rw [div_mem_lattice_iff F _ _ _ 0 hρ, add_zero]
    apply neg_mem_lattice
    rw [div_mem_lattice_iff F _ _ _ _ hN, mem_lattice, hs, WithTop.coe_le_coe]
    omega
  let z : ringOfIntegers F := ⟨_, (mem_lattice_zero_iff F).mp ht⟩
  have hz : (z : F) * (A.normPi : F) ^ h = -(s / N) :=
    div_mul_cancel₀ _ (pow_ne_zero _ A.normPi_uniformizer.ne_zero)
  refine ⟨z, hz, ?_⟩
  let v := leadingUnit F A.normPi A.normPi_uniformizer h s hs
  have hz' : z * teichmuller F a ^ 3 = -v := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_neg,
      ← A.normalized_depressed_norm hp a hn N s he]
    change _ = -(s * (A.normPi : F) ^ h)
    rw [congrArg (fun n : ℕ => (A.normPi : F) ^ n) hm, two_mul, pow_add,
      mul_left_comm, ← mul_assoc (z : F), hz]
    field_simp [(ord_ne_top_iff F).mp (show ord F N ≠ ⊤ by rw [hN]; simp)]
  have heq := congrArg (residueMap F) hz'
  rw [map_mul, map_pow, residueMap_teichmuller, map_neg] at heq
  have hd : A.derivativeDigit h hdiff = residueMap F v / a ^ 2 := by
    rw [derivativeDigit, A.boundary_derivative_residue p₃ h (by omega) hm hp hdiff a ha hn
      N s he hs A.normPi A.normPi_uniformizer A.normPi_val, RingEquiv.symm_apply_apply]
  rw [hd, div_div, ← pow_succ, ← neg_div, eq_div_iff (pow_ne_zero _ ha)]
  exact heq

include hk ha hn in
private theorem correction_cube_ratio :
    k (A.paramUnit ^ 3 / A.scalarUnits A.normUnit) = k (A.scalarUnits ρ) ^ m := by
  have heq : A.normUnit * ρ ^ m = teichmullerUnit F a ha ^ 3 := by
    apply Units.ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact A.normalized_norm a hn
  have hc := A.correction_cube ψ hψ h a k hk
  have hv := congrArg (fun t => k (A.scalarUnits t)) heq
  rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, hc] at hv
  rw [map_div, map_pow, hc, one_div, inv_eq_iff_mul_eq_one]
  exact hv

include hψ₀ hm hp hdiff hn ha hk he hs

/-- Compute the correction using only the derivative digit and the
order of the linear coefficient. -/
theorem correction_norm_uniformizer :
    k (A.scalarUnits ρ) = Ψ ((h : ResidueField F) / (a * A.derivativeDigit h hdiff ^ 2)) := by
  apply recover_norm_value h Ψ _ _ (A.correction_cube ψ hψ h a k hk _) hm hp
  rw [← A.correction_cube_ratio ψ hψ h a ha hn k hk]
  obtain ⟨z, hz, hr⟩ := A.norm_cube_digit h hm hp hdiff a ha hn N s he hs
  let u := A.paramUnit ^ 3 / A.scalarUnits A.normUnit
  have hu : (u : A.E) = 1 + ι ((z : F) * (A.normPi : F) ^ h) * A.β := by
    have hne : ι A.N ≠ 0 := (A.scalarUnits A.normUnit).ne_zero
    rw [hz, ← A.depressed_norm_eq hp N s he, map_neg, map_div₀]
    unfold u
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    change A.β ^ 3 / ι A.N = _
    field_simp
    rw [A.depressed_norm_eq hp N s he]
    unfold Depressed at he
    linear_combination he
  have hb : A.normPiDigit h A.normPi A.normPi_uniformizer = 1 := by
    have hratio : A.normPiRatio A.normPi A.normPi_uniformizer = 1 :=
      Subtype.ext (div_self A.normPi_uniformizer.ne_zero)
    rw [normPiDigit, hratio, one_pow, map_one]
  obtain ⟨x, hx, hres⟩ := A.boundary_top_digit h hm hp hdiff a hn
    A.normPi A.normPi_uniformizer z
  rw [hr, hb, div_one, neg_mul, div_mul_cancel₀ _ ha] at hres
  rw [hx] at hu
  refine (A.correction_top_integral ψ hψ hψ₀ h hm hp hdiff a ha k hk x _ hres u hu).trans
    (congrArg Ψ ?_)
  field_simp [A.derivativeDigit_ne_zero h hdiff]

/-- The initial field identity κ(Nm π) = Ψ(h/r₁) in the residue
coordinates used for the quartic. -/
theorem boundary_norm_correction_value
    (hN : ord F N = ((-(m : ℤ) : ℤ) : WithTop ℤ)) (ϖ : ringOfIntegers F)
    (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
    (y : ResidueField F) (hy : s = liftSecond h ϖ y) :
    k (A.scalarUnits ρ) =
      Ψ ((h : ResidueField F) / (y ^ 2 / residueMap F (leadingUnit F ϖ hϖ m N hN))) := by
  obtain ⟨_, _, hr, hd⟩ := A.boundary_ratio_derivative h hm hp a ha hn N s he hN ϖ hϖ y
    p₃ (by omega) hdiff hs hy
  rw [hr.symm.trans hd]
  exact A.correction_norm_uniformizer ψ hψ hψ₀ h hm hp hdiff a ha hn k hk N s he hs

end GL3LLC.CubicParameter
