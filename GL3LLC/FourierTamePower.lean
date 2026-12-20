import GL3LLC.FourierTraceDt
import GL3LLC.TameQuadraticPullback
import GL3LLC.WittStandard

/-!
# Tame power substitutions in the Fourier comparison

For the covering `t = v^a`, the norm of `v` includes the sign of the
constant coefficient of its minimal polynomial. When `a ≡ 1` modulo
three the logarithmic character pulls back unchanged. The Swan
conductor scales by `a` and the linearizer is carried by substitution.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.TamePower

open HahnSeries LaurentEmbedding ArtinTraceCharacter WittPolar

noncomputable section

variable (k : Type) [Field k] (a : ℕ) (ha : 0 < a)

def param : k⸨X⸩ := single (a : ℤ) 1

theorem order_param : (param k a).order = (a : ℤ) := order_single one_ne_zero

include ha in
theorem positive : 0 < (param k a).order := by
  rw [order_param]
  exact_mod_cast ha

abbrev FieldExt (k : Type) [Field k] (a : ℕ) (ha : 0 < a) :=
  Extension (param k a) (positive k a ha)

/-- The parameter of the extension field. -/
def uniformizer : (FieldExt k a ha)ˣ :=
  Units.map (Extension.identify _ (positive k a ha)).toMonoidHom (parameterUnit k)

theorem degree : Module.finrank k⸨X⸩ (FieldExt k a ha) = a := by
  rw [Extension.degree, order_param, Int.toNat_natCast]

theorem ramification [Finite k] : ramificationIndex k⸨X⸩ (FieldExt k a ha) = a := by
  rw [Extension.ramification, order_param, Int.toNat_natCast]

theorem residue [Finite k] : residueDegree k⸨X⸩ (FieldExt k a ha) = 1 :=
  Extension.residue _ _

theorem separable [CharP k 3] (hp : ¬ 3 ∣ a) :
    Algebra.IsSeparable k⸨X⸩ (FieldExt k a ha) :=
  Extension.separable_of_tame _ _ a (order_param k a) hp

theorem param_power :
    (uniformizer k a ha : FieldExt k a ha) ^ a =
      algebraMap k⸨X⸩ (FieldExt k a ha) (parameterUnit k : k⸨X⸩) := by
  rw [parameterUnit_val, Extension.parameter]
  change (Extension.identify _ (positive k a ha) (single 1 1)) ^ a = _
  rw [← map_pow, monomial_pow]
  rfl

theorem minpoly_uniformizer :
    minpoly k⸨X⸩ (uniformizer k a ha : FieldExt k a ha) =
      Polynomial.X ^ a - Polynomial.C (single 1 1) := by
  let T := param k a
  let hT := positive k a ha
  let pb := powerBasis T hT (Extension.identify T hT) (Extension.algebraMap_apply T hT)
  change minpoly k⸨X⸩ pb.gen = _
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
    (Polynomial.monic_X_pow_sub_C _ ha.ne')
  · apply minpoly.dvd
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
    exact param_power k a ha
  rw [Polynomial.natDegree_X_pow_sub_C, pb.natDegree_minpoly, ← pb.finrank, degree k a ha]

theorem norm_parameter :
    normUnits k⸨X⸩ (FieldExt k a ha) (uniformizer k a ha) =
      (-1)^(a+1) * parameterUnit k := by
  let T := param k a
  let hT := positive k a ha
  let pb := powerBasis T hT (Extension.identify T hT) (Extension.algebraMap_apply T hT)
  apply Units.ext
  rw [coe_normUnits, norm_apply, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, parameterUnit_val]
  change Algebra.norm k⸨X⸩ pb.gen = _
  have hm : minpoly k⸨X⸩ pb.gen = Polynomial.X ^ a - Polynomial.C (single 1 1) :=
    minpoly_uniformizer k a ha
  rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm, ← pb.finrank, degree k a ha,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg ha.ne, Polynomial.coeff_C_zero,
    pow_succ]
  ring

theorem param_zpow (j : ℤ) : param k a ^ j = single ((a : ℤ)*j) 1 := by
  rw [param, RatFunc.single_zpow, RatFunc.single_zpow ((a : ℤ)*j), zpow_mul]

/-- All coefficients at multiples of the degree agree, including poles. -/
theorem embed_coeff_mul (x : k⸨X⸩) (j : ℤ) :
    (embed (param k a) (positive k a ha) x).coeff ((a : ℤ)*j) = x.coeff j := by
  have hp : (0 : ℤ) < a := by exact_mod_cast ha
  have hh : (a : ℤ)*j < (param k a).order*(j+1) := by
    rw [order_param, mul_add, mul_one]
    omega
  rw [embed_coeff _ _ x (j+1) _ hh, Finset.sum_eq_single j]
  · rw [param_zpow, C_apply, single_mul_single, zero_add, mul_one, coeff_single_same]
  · intro d _ hd
    rw [param_zpow, C_apply, single_mul_single, zero_add]
    exact coeff_single_of_ne (mt (mul_left_cancel₀ hp.ne') hd.symm)
  intro hj
  rw [Finset.mem_Ico] at hj
  rw [coeff_eq_zero_of_lt_order (show j < x.order by omega), map_zero, zero_mul, coeff_zero]

theorem embed_coeff_neg (x : k⸨X⸩) (d : ℕ) :
    (embed (param k a) (positive k a ha) x).coeff (-((a*d : ℕ) : ℤ)) =
      x.coeff (-(d : ℤ)) := by
  simpa only [mul_neg, Nat.cast_mul] using embed_coeff_mul k a ha x (-(d : ℤ))

theorem derivative_param :
    LaurentSeries.derivative k (param k a) = single ((a : ℤ) - 1) (a : k) := by
  ext i
  rw [LaurentSupport.derivative_coeff, param]
  by_cases h : i = (a : ℤ)-1
  · subst i
    rw [sub_add_cancel, coeff_single_same, coeff_single_same]
    simp
  rw [coeff_single_of_ne (show i+1 ≠ a by omega), coeff_single_of_ne h, mul_zero]

/-- The trace on logarithmic residues has the degree as its multiplier. -/
theorem trace_coeff_zero (x : k⸨X⸩) :
    (Algebra.trace k⸨X⸩ (FieldExt k a ha) (Extension.identify _ (positive k a ha) x)).coeff 0 =
      (a : k) * x.coeff 0 := by
  let T := param k a
  let hT := positive k a ha
  have he : Extension.identify T hT (T⁻¹ * x) =
      (single (-1) 1 : k⸨X⸩) • Extension.identify T hT x := by
    rw [Algebra.smul_def, Extension.algebraMap_apply, RatFunc.single_zpow, map_zpow₀,
      embed_X, zpow_neg_one, ← map_mul]
  have ht := Extension.trace_residue_general T hT (T⁻¹ * x)
  rw [he, map_smul, smul_eq_mul, LaurentSupport.residue_single_neg_one_mul, one_mul,
    mul_right_comm, derivative_param, show T⁻¹ = (single (a : ℤ) (1 : k))⁻¹ from rfl,
    inv_single, single_mul_single, inv_one, one_mul,
    show -(a : ℤ) + (a-1) = -1 by omega, LaurentSupport.residue_single_neg_one_mul] at ht
  exact ht

theorem separable_of_modEq [CharP k 3] (hmod : a ≡ 1 [MOD 3]) :
    Algebra.IsSeparable k⸨X⸩ (FieldExt k a ha) :=
  separable k a ha (by unfold Nat.ModEq at hmod; omega)

private theorem data_ext {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (φ ψ : LocalAddCharData F)
    (h : ∀ x, φ.character x = ψ.character x) : φ = ψ := by
  have e := ContinuousAddChar.ext h
  cases φ with
  | mk f d hf =>
    cases ψ with
    | mk g b hg =>
      change f = g at e
      subst g
      cases hf.unique hg
      rfl

variable [Finite k] [CharP k 3]

theorem trace_psi (hmod : a ≡ 1 [MOD 3]) :
    letI := separable_of_modEq k a ha hmod
    traceAddCharData k⸨X⸩ (FieldExt k a ha) (laurentPsi k) = laurentPsi k := by
  letI := separable_of_modEq k a ha hmod
  apply data_ext (F := k⸨X⸩)
  intro x
  change (laurentPsi k).character
    (Algebra.trace k⸨X⸩ (FieldExt k a ha) (Extension.identify _ (positive k a ha) x)) =
      (laurentPsi k).character x
  have hcast : (a : k) = 1 := by
    simpa using (CharP.natCast_eq_natCast k 3).mpr hmod
  rw [laurentPsi_units, laurentPsi_units, trace_coeff_zero k a ha, hcast, one_mul]

/-- Pullback by the norm expressed in the extension coordinate. -/
def pull (ν : ContinuousQuasiChar k⸨X⸩) : ContinuousQuasiChar k⸨X⸩ :=
  ν.compNorm (S := FieldExt k a ha)

omit [CharP k 3] in
theorem pull_apply (ν : ContinuousQuasiChar k⸨X⸩) (u : k⸨X⸩ˣ) :
    pull k a ha ν u = ν (normUnits k⸨X⸩ (FieldExt k a ha) u) := rfl

omit [CharP k 3] in
theorem pull_parameter (ν : ContinuousQuasiChar k⸨X⸩) :
    pull k a ha ν (parameterUnit k) = ν ((-1)^(a+1) * parameterUnit k) :=
  congrArg ν (norm_parameter k a ha)

theorem sw_pull (hp : ¬ 3 ∣ a) (ν : ContinuousQuasiChar k⸨X⸩) :
    sw (pull k a ha ν) = a * sw ν := by
  letI := separable k a ha hp
  exact BoundaryFieldPullback.swan k⸨X⸩ (FieldExt k a ha) a (ramification k a ha)
    (ringChar.eq _ 3) (by rwa [degree k a ha]) (canonicalLocalQuasiCharData _ ν)
    (canonicalLocalQuasiCharData _ ν.compNorm) rfl

theorem linearizes (hmod : a ≡ 1 [MOD 3]) (ν : ContinuousQuasiChar k⸨X⸩) (c : k⸨X⸩)
    (hc : CubicWeil.Linearizes k⸨X⸩ (laurentPsi k) (canonicalLocalQuasiCharData _ ν) c) :
    sw (pull k a ha ν) = a * sw ν ∧
      CubicWeil.Linearizes k⸨X⸩ (laurentPsi k)
        (canonicalLocalQuasiCharData _ (pull k a ha ν))
        (embed (param k a) (positive k a ha) c) := by
  letI := separable_of_modEq k a ha hmod
  have hp : ¬ 3 ∣ a := by unfold Nat.ModEq at hmod; omega
  have h := TameQuadraticPullback.linearizes k⸨X⸩ (FieldExt k a ha) a (ramification k a ha)
    (ringChar.eq _ 3) (by rwa [degree k a ha]) (laurentPsi k) (laurentPsi_conductor k)
    (canonicalLocalQuasiCharData _ ν) (canonicalLocalQuasiCharData _ ν.compNorm) rfl c hc
  rw [trace_psi k a ha hmod] at h
  exact h

end

end GL3LLC.Fourier.TamePower
