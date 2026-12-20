import GL3LLC.LaurentResidueCharacter
import GL3LLC.LaurentSupport

/-!
# Artin–Schreier characters from Laurent residues

The residue formula defines a continuous character and factors through
the Artin–Schreier quotient by Frobenius minus the identity. The top
nontrivial unit layer detects a leading pole of order prime to three.
-/

open LanglandsFirstMainLemma Filter Topology
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open ResidualCharThree CubicResidueData

noncomputable section

variable (k : Type) [Field k]

/-- The derivation `t d/dt` preserves every valuation lattice. -/
def euler (f : k⸨X⸩) : k⸨X⸩ :=
  HahnSeries.single 1 1 * LaurentSeries.derivative k f

theorem euler_coeff (f : k⸨X⸩) (i : ℤ) : (euler k f).coeff i = (i : k) * f.coeff i := by
  simp [euler, HahnSeries.coeff_single_mul]

theorem euler_mul (f g : k⸨X⸩) : euler k (f * g) = f * euler k g + g * euler k f := by
  unfold euler
  rw [LaurentSupport.derivative_mul]
  ring

@[simp] theorem euler_one : euler k 1 = 0 := by
  simpa [euler] using congrArg (HahnSeries.single (1 : ℤ) (1 : k) * ·)
    (LaurentSupport.derivative_natCast_zero (k := k) 1)

@[simp] theorem euler_one_add (x : k⸨X⸩) : euler k (1 + x) = euler k x := by
  rw [show euler k (1 + x) = euler k 1 + euler k x by simp [euler, mul_add], euler_one, zero_add]

theorem euler_single (n : ℤ) (a : k) :
    euler k (HahnSeries.single n a) = HahnSeries.single n ((n : k) * a) := by
  ext i
  rw [euler_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split <;> simp_all

variable [Finite k]

theorem euler_mem_lattice {d : ℤ} {f : k⸨X⸩} (hf : f ∈ lattice k⸨X⸩ d) :
    euler k f ∈ lattice k⸨X⸩ d := by
  rw [laurent_mem_lattice_iff]
  intro i hi
  rw [euler_coeff, coeff_zero_of_mem_lattice k hf hi, mul_zero]

variable [CharP k 3]

private def asHom (f : k⸨X⸩) : k⸨X⸩ˣ →* ℂˣ where
  toFun x := (laurentPsi k).character (f * euler k (x : k⸨X⸩) / (x : k⸨X⸩))
  map_one' := by simp [ContinuousAddChar.map_zero_eq_one]
  map_mul' x y := by
    rw [Units.val_mul, euler_mul, ← ContinuousAddChar.map_add_eq_mul]
    congr 1
    field_simp
    ring

private theorem asHom_trivial (f : k⸨X⸩) (N : ℕ) (hf : f ∈ lattice k⸨X⸩ (-(N : ℤ)))
    (u : k⸨X⸩ˣ) (hu : u ∈ unitFiltration k⸨X⸩ (N + 1)) : asHom k f u = 1 := by
  have ho := (mem_unitGroup_iff_ord_eq_zero _ u).mp (unitFiltration_le_unitGroup _ _ hu)
  have hi : (u : k⸨X⸩)⁻¹ ∈ lattice k⸨X⸩ 0 := by
    rw [mem_lattice, ord_inv, ho, neg_zero]
    simp
  have hd := euler_mem_lattice k ((mem_unitFiltration_succ_iff_sub_mem_lattice _ _ u).mp hu)
  rw [show euler k ((u : k⸨X⸩) - 1) = euler k (u : k⸨X⸩) by
    rw [← euler_one_add, add_sub_cancel]] at hd
  change (laurentPsi k).character (f * euler k (u : k⸨X⸩) / (u : k⸨X⸩)) = 1
  rw [div_eq_mul_inv]
  exact ((laurentPsi k).trivialOnLattice_iff _).mpr (by rw [laurentPsi_conductor]; omega) _
    (mul_mem_lattice _ (mul_mem_lattice _ hf hd) hi)

private theorem asHom_continuous (f : k⸨X⸩) : Continuous (asHom k f) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, f ∈ lattice k⸨X⸩ (-(N : ℤ)) := by
    by_cases h : f = 0
    · exact ⟨0, h.symm ▸ zero_mem _⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff _).mpr h)
    refine ⟨(-n).toNat, ?_⟩
    rw [mem_lattice, ← hn, WithTop.coe_le_coe]
    omega
  apply continuous_of_continuousAt_one
  change Tendsto (asHom k f) (𝓝 (1 : k⸨X⸩ˣ)) (𝓝 (asHom k f 1))
  rw [map_one]
  apply tendsto_const_nhds.congr'
  have hm : (unitFiltration k⸨X⸩ (N + 1) : Set k⸨X⸩ˣ) ∈ 𝓝 1 :=
    (unitFiltration_hasBasis_nhds_one _).mem_iff.mpr ⟨N, trivial, Set.Subset.rfl⟩
  filter_upwards [hm] with u hu using (asHom_trivial k f N hN u hu).symm

/-- The length-one Artin–Schreier character in its residue realization. -/
def asChar (f : k⸨X⸩) : ContinuousQuasiChar k⸨X⸩ :=
  ⟨asHom k f, asHom_continuous k f⟩

theorem asChar_euler (f : k⸨X⸩) (x : k⸨X⸩ˣ) :
    asChar k f x = (laurentPsi k).character (f * euler k (x : k⸨X⸩) / (x : k⸨X⸩)) := rfl

theorem asChar_apply (f : k⸨X⸩) (x : k⸨X⸩ˣ) :
    asChar k f x = (laurentPsi k).character
      (HahnSeries.single 1 1 * f * LaurentSeries.derivative k (x : k⸨X⸩) / (x : k⸨X⸩)) := by
  rw [asChar_euler, euler, mul_left_comm, ← mul_assoc]

/-- The logarithmic differential residue formula for every nonzero argument. -/
theorem asChar_residue (f : k⸨X⸩) (x : k⸨X⸩ˣ) :
    asChar k f x = absoluteTraceAddCharThreeUnits k standardPsi0
      (LaurentSupport.residue (f * LaurentSeries.derivative k (x : k⸨X⸩) / (x : k⸨X⸩))) := by
  rw [asChar_apply, laurentPsi_units, mul_assoc, mul_div_assoc,
    HahnSeries.coeff_single_mul, one_mul, zero_sub]
  rfl

theorem asChar_exp (f : k⸨X⸩) (x : k⸨X⸩ˣ) :
    (asChar k f x : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (absoluteTraceThree k (LaurentSupport.residue
        (f * LaurentSeries.derivative k (x : k⸨X⸩) / (x : k⸨X⸩)))).val / 3) := by
  rw [asChar_residue]
  exact standardPsi0_apply _

theorem asChar_add (f g : k⸨X⸩) : asChar k (f + g) = asChar k f * asChar k g := by
  apply DFunLike.ext
  intro x
  rw [ContinuousQuasiChar.mul_apply, asChar_euler, asChar_euler, asChar_euler,
    add_mul, add_div, ContinuousAddChar.map_add_eq_mul]

@[simp] theorem asChar_zero : asChar k 0 = 1 := by
  apply DFunLike.ext
  intro x
  rw [asChar_euler, zero_mul, zero_div, ContinuousAddChar.map_zero_eq_one]
  rfl

theorem asChar_neg (f : k⸨X⸩) : asChar k (-f) = (asChar k f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← asChar_add, neg_add_cancel, asChar_zero]

theorem asChar_trivial (f : k⸨X⸩) (N : ℕ) (hf : f ∈ lattice k⸨X⸩ (-(N : ℤ))) :
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ (asChar k f) (N + 1) := asHom_trivial k f N hf

theorem asChar_conductor_le (f : k⸨X⸩) (N : ℕ) (hf : f ∈ lattice k⸨X⸩ (-(N : ℤ))) :
    (canonicalLocalQuasiCharData k⸨X⸩ (asChar k f)).conductor ≤ N + 1 :=
  (canonicalLocalQuasiCharData k⸨X⸩ (asChar k f)).isConductor.minimal _ (asChar_trivial k f N hf)

omit [Finite k] in
private theorem euler_iterate_three (x : k⸨X⸩) : euler k (euler k (euler k x)) = euler k x := by
  ext i
  simp only [euler_coeff]
  by_cases h : (3 : ℤ) ∣ i
  · rw [(CharP.intCast_eq_zero_iff k 3 i).mpr h]
    simp
  · rw [← mul_assoc, ← sq, LaurentSupport.intCast_sq_eq_one_of_not_three_dvd i h, one_mul]

omit [Finite k] in
private theorem euler_dlog (x g : k⸨X⸩) (hx : x ≠ 0) (hg : euler k x = x * g) :
    g = g ^ 3 + euler k (euler k g) := by
  have h2 : euler k (euler k x) = x * (g * g + euler k g) := by
    rw [hg, euler_mul, hg]
    ring
  have h3 := euler_iterate_three k x
  rw [h2, euler_mul, hg, show euler k (g * g + euler k g) =
    euler k (g * g) + euler k (euler k g) by simp [euler, mul_add], euler_mul] at h3
  have hzero : (3 : k⸨X⸩) = 0 := CharP.cast_eq_zero k⸨X⸩ 3
  apply mul_left_cancel₀ hx
  linear_combination -h3 + hzero * (x * g * euler k g)

omit [Finite k] in
private theorem residue_cube_dlog (f x : k⸨X⸩) (hx : x ≠ 0) :
    (f ^ 3 * euler k x / x).coeff 0 = (f * euler k x / x).coeff 0 ^ 3 := by
  let g := euler k x / x
  have hg : euler k x = x * g := (mul_div_cancel₀ _ hx).symm
  have hd : euler k (f ^ 3) = 0 := by rw [euler, LaurentSupport.derivative_cube_zero, mul_zero]
  have hz : (f ^ 3 * euler k (euler k g)).coeff 0 = 0 := by
    have h : euler k (f ^ 3 * euler k g) = f ^ 3 * euler k (euler k g) := by
      rw [euler_mul, hd, mul_zero, add_zero]
    rw [← h, euler_coeff, Int.cast_zero, zero_mul]
  rw [mul_div_assoc, mul_div_assoc]
  change (f ^ 3 * g).coeff 0 = (f * g).coeff 0 ^ 3
  calc
    _ = (f ^ 3 * (g ^ 3 + euler k (euler k g))).coeff 0 := by
      exact congrArg (fun y => (f ^ 3 * y).coeff 0) (euler_dlog k x g hx hg)
    _ = _ := by
      rw [mul_add, HahnSeries.coeff_add, hz, add_zero, ← mul_pow, LaurentSupport.coeff_zero_cube]

/-- Frobenius invariance on the Artin–Schreier parameter. -/
theorem asChar_cube (f : k⸨X⸩) : asChar k (f ^ 3) = asChar k f := by
  letI := Fintype.ofFinite k
  apply DFunLike.ext
  intro x
  rw [asChar_euler, asChar_euler, laurentPsi_units, laurentPsi_units,
    residue_cube_dlog k f _ x.ne_zero, absoluteTraceAddCharThreeUnits_cube]

theorem asChar_add_coboundary (f g : k⸨X⸩) :
    asChar k (f + (g ^ 3 - g)) = asChar k f := by
  rw [sub_eq_add_neg, asChar_add, asChar_add, asChar_neg, asChar_cube, mul_inv_cancel, mul_one]

omit [CharP k 3] in
private theorem unit_mem_one {r : ℕ} {x : k⸨X⸩} {u : k⸨X⸩ˣ}
    (hx : x ∈ lattice k⸨X⸩ r) (hr : 0 < r) (hu : (u : k⸨X⸩) = 1 + x) :
    u ∈ unitFiltration k⸨X⸩ 1 := by
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hu, add_sub_cancel_left]
  exact lattice_antitone _ (by omega) hx

private theorem asChar_approx (f : k⸨X⸩) (N : ℕ) (hf : f ∈ lattice k⸨X⸩ (-(N : ℤ)))
    (x : k⸨X⸩) (r : ℕ) (hx : x ∈ lattice k⸨X⸩ r) (hr : N < 3 * r)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    asChar k f u = (laurentPsi k).character (f * euler k x * (1 - x)) := by
  have hu1 := unit_mem_one k hx (by omega) hu
  have ho := (mem_unitGroup_iff_ord_eq_zero _ u).mp (unitFiltration_le_unitGroup _ _ hu1)
  have herror : f * euler k x * (x * x) / (u : k⸨X⸩) ∈ lattice k⸨X⸩ 1 := by
    rw [div_mem_lattice_iff _ _ _ 0 1 ho]
    exact lattice_antitone _ (by omega) (mul_mem_lattice _
      (mul_mem_lattice _ hf (euler_mem_lattice k hx)) (mul_mem_lattice _ hx hx))
  have heq : f * euler k (u : k⸨X⸩) / (u : k⸨X⸩) = f * euler k x * (1 - x) +
      f * euler k x * (x * x) / (u : k⸨X⸩) := by
    field_simp
    rw [hu, euler_one_add]
    ring
  rw [asChar_euler, heq, ContinuousAddChar.map_add_eq_mul,
    ((laurentPsi k).trivialOnLattice_iff 1).mpr (by simp) _ herror, mul_one]

/-- Above half depth the logarithmic derivative can be replaced by the
ordinary derivative of the displacement. -/
theorem asChar_linear (f : k⸨X⸩) (N : ℕ) (hf : f ∈ lattice k⸨X⸩ (-(N : ℤ)))
    (x : k⸨X⸩) (r : ℕ) (hx : x ∈ lattice k⸨X⸩ r) (hr : N < 2 * r)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    asChar k f u = (laurentPsi k).character (f * euler k x) := by
  have hz := coeff_zero_of_mem_lattice k
    (mul_mem_lattice _ (mul_mem_lattice _ hf (euler_mem_lattice k hx)) hx)
    (show (0 : ℤ) < -N + (r : ℤ) + r by omega)
  rw [asChar_approx k f N hf x r hx (by omega) u hu, laurentPsi_units, laurentPsi_units,
    mul_sub, mul_one, HahnSeries.coeff_sub, hz, sub_zero]

omit [Finite k] in
private theorem euler_truncatedLog (x : k⸨X⸩) :
    euler k (x - x ^ 2 / 2) = euler k x * (1 - x) := by
  have h2 : (2 : k⸨X⸩) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff k⸨X⸩ 3 2).not.mpr (by decide)
  have hd : LaurentSeries.derivative k (2 : k⸨X⸩) = 0 := by
    simpa using LaurentSupport.derivative_natCast_zero (k := k) 2
  unfold euler
  rw [map_sub, LaurentSupport.derivative_div _ _ h2, hd, mul_zero, sub_zero, sq,
    LaurentSupport.derivative_mul]
  field_simp
  ring

/-- Quadratic unit evaluation by integration by parts. The discarded term
has order at least `3*r-N`, hence zero logarithmic residue. -/
theorem asChar_unit (f : k⸨X⸩) (N : ℕ) (hf : f ∈ lattice k⸨X⸩ (-(N : ℤ)))
    (x : k⸨X⸩) (r : ℕ) (hx : x ∈ lattice k⸨X⸩ r) (hr : N < 3 * r)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    asChar k f u = (laurentPsi k).character (-euler k f * (x - x ^ 2 / 2)) := by
  have hparts : f * euler k x * (1 - x) =
      -euler k f * (x - x ^ 2 / 2) + euler k (f * (x - x ^ 2 / 2)) := by
    rw [euler_mul, euler_truncatedLog]
    ring
  rw [asChar_approx k f N hf x r hx hr u hu, hparts, laurentPsi_units, laurentPsi_units,
    HahnSeries.coeff_add, euler_coeff, Int.cast_zero, zero_mul, add_zero]

theorem asChar_unit_exp (f : k⸨X⸩) (N : ℕ) (hf : f ∈ lattice k⸨X⸩ (-(N : ℤ)))
    (x : k⸨X⸩) (r : ℕ) (hx : x ∈ lattice k⸨X⸩ r) (hr : N < 3 * r)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    (asChar k f u : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (absoluteTraceThree k (LaurentSupport.residue
        (-LaurentSeries.derivative k f * (x - x ^ 2 / 2)))).val / 3) := by
  rw [asChar_unit k f N hf x r hx hr u hu, laurentPsi_exp, euler, ← mul_neg,
    mul_assoc (HahnSeries.single (1 : ℤ) (1 : k)),
    HahnSeries.coeff_single_mul, one_mul, zero_sub]
  rfl

/-- The same evaluation holds for every character differing from this one
by a tame factor. -/
theorem asChar_tame_unit (f : k⸨X⸩) (N : ℕ) (hf : f ∈ lattice k⸨X⸩ (-(N : ℤ)))
    (χ : ContinuousQuasiChar k⸨X⸩)
    (ht : QuasiCharTrivialOnUnitFiltration k⸨X⸩ (χ * (asChar k f)⁻¹) 1)
    (x : k⸨X⸩) (r : ℕ) (hx : x ∈ lattice k⸨X⸩ r) (hr : N < 3 * r)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    χ u = (laurentPsi k).character (-euler k f * (x - x ^ 2 / 2)) := by
  have hu1 := unit_mem_one k hx (by omega) hu
  have he : χ u * (asChar k f u)⁻¹ = 1 := ht u hu1
  rw [← asChar_unit k f N hf x r hx hr u hu]
  exact mul_inv_eq_one.mp he

omit [CharP k 3] in
theorem laurent_coeff_ne_zero_of_ord {f : k⸨X⸩} {i : ℤ}
    (hf : ord k⸨X⸩ f = (i : WithTop ℤ)) : f.coeff i ≠ 0 := by
  intro h
  have hmem : f ∈ lattice k⸨X⸩ (i + 1) := by
    apply (laurent_mem_lattice_iff _ _ _).mpr
    intro j hj
    rcases lt_or_eq_of_le (show j ≤ i by omega) with hji | hji
    · exact coeff_zero_of_mem_lattice k ((mem_lattice _).mpr hf.ge) hji
    · rwa [hji]
  rw [mem_lattice, hf, WithTop.coe_le_coe] at hmem
  omega

omit [CharP k 3] in
theorem laurent_single_mem (i : ℤ) (a : k) : HahnSeries.single i a ∈ lattice k⸨X⸩ i := by
  rw [laurent_mem_lattice_iff]
  intro j hj
  rw [HahnSeries.coeff_single, if_neg hj.ne]

/-- The character on the top principal-unit layer is the residue character
with coefficient `m * f.coeff (-m)`. -/
theorem asChar_leading (f : k⸨X⸩) (m : ℕ) (hm : 0 < m) (hf : f ∈ lattice k⸨X⸩ (-(m : ℤ)))
    (a : k) (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + HahnSeries.single (m : ℤ) a) :
    asChar k f u = absoluteTraceAddCharThreeUnits k standardPsi0
      (f.coeff (-(m : ℤ)) * ((m : k) * a)) := by
  rw [asChar_linear k f m hf _ m (laurent_single_mem k m a) (by omega) u hu,
    laurentPsi_units, euler_single, HahnSeries.coeff_mul_single, zero_sub, Int.cast_natCast]

theorem asChar_conductor (f : k⸨X⸩) (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (hf : ord k⸨X⸩ f = ((-(m : ℤ)) : WithTop ℤ)) :
    IsMultiplicativeConductor k⸨X⸩ (asChar k f) (m + 1) := by
  have hmem := (mem_lattice k⸨X⸩).mpr hf.ge
  apply IsMultiplicativeConductor.of_succ_boundary (asChar_trivial k f m hmem)
  intro hvan
  letI := ZMod.algebra k 3
  obtain ⟨b, hb⟩ := Algebra.trace_surjective (ZMod 3) k 1
  have hfn := laurent_coeff_ne_zero_of_ord k hf
  have hmn := (CharP.cast_eq_zero_iff k 3 m).not.mpr hp
  let a := b / (f.coeff (-(m : ℤ)) * (m : k))
  let u := positiveUnitOfLattice k⸨X⸩ hm ⟨_, laurent_single_mem k m a⟩
  have h := hvan u.val u.property
  rw [asChar_leading k f m hm hmem a u.val (coe_positiveUnitOfLattice _ _ _),
    ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hfn hmn)] at h
  have hh : ZMod.stdAddChar (Algebra.trace (ZMod 3) k b) = 1 := congrArg Units.val h
  rw [hb, ← (ZMod.stdAddChar (N := 3)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at hh
  exact one_ne_zero hh

theorem asChar_conductor_eq (f : k⸨X⸩) (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (hf : ord k⸨X⸩ f = ((-(m : ℤ)) : WithTop ℤ)) :
    (canonicalLocalQuasiCharData k⸨X⸩ (asChar k f)).conductor = m + 1 :=
  (canonicalLocalQuasiCharData k⸨X⸩ (asChar k f)).isConductor.unique (asChar_conductor k f m hm hp hf)

end

end GL3LLC.Fourier
