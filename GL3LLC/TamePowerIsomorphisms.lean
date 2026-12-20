import GL3LLC.CubicDifferent

/-!
# Isomorphisms of totally ramified tame power extensions

The ratio of two uniformizers with the prescribed powers is a
Teichmüller lift. Its residue determines the isomorphism uniquely.
Conversely each admissible residue gives an image of the generator
with the correct minimal polynomial.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.TamePowerIsomorphisms

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

section Residue

variable (D : Type) [Field D] [ValuativeRel D] [TopologicalSpace D]
    [IsNonarchimedeanLocalField D] [Algebra F D] [ValuativeExtension F D]
    [Module.Finite F D]

omit [Module.Finite F D] in
private theorem residue_lift (c : ResidueField F) :
    residueMap D (algebraMap (ringOfIntegers F) (ringOfIntegers D) (teichmuller F c)) =
      extensionResidueMap F D c := by
  change extensionResidueMap F D (residueMap F (teichmuller F c)) = _
  rw [residueMap_teichmuller]

private theorem residue_surjective (hr : residueDegree F D = 1) :
    Function.Surjective (extensionResidueMap F D) := by
  rw [residueDegree_eq_finrank_residueField] at hr
  letI : Module.Free (ResidueField F) (ResidueField D) :=
    Module.Free.of_divisionRing (ResidueField F) (ResidueField D)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).surjective

omit [Module.Finite F D] in
private theorem eq_of_pow_eq (n : ℕ) (hp : ¬ residueCharacteristic F ∣ n)
    (x y : ringOfIntegers D) (he : x ^ n = y ^ n)
    (hr : residueMap D x = residueMap D y) (hx : residueMap D x ≠ 0) :
    x = y := by
  have hn : (n : ResidueField F) ≠ 0 :=
    (CharP.cast_eq_zero_iff (ResidueField F) (ringChar (ResidueField F)) n).not.mpr hp
  have hn' : (n : ResidueField D) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (extensionResidueMap F D)).mpr hn
  have hsum : (∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) ≠ 0 := by
    intro hz
    have hm := congrArg (residueMap D) hz
    rw [RingHom.map_geom_sum₂, ← hr, geom_sum₂_self, map_zero] at hm
    exact mul_ne_zero hn' (pow_ne_zero _ hx) hm
  have h := geom_sum₂_mul x y n
  rw [he, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsum)

/-- A tame root of a base Teichmüller unit is a base Teichmüller unit. -/
theorem exists_residue_root (n : ℕ) (hn : 0 < n) (hp : ¬ residueCharacteristic F ∣ n)
    (hr : residueDegree F D = 1) (c : (ResidueField F)ˣ) (w : D)
    (hw : w ^ n = algebraMap F D (teichmuller F c : F)) :
    ∃ z : (ResidueField F)ˣ, z ^ n = c ∧ w = algebraMap F D (teichmuller F z : F) := by
  letI := ringOfIntegers_isIntegralClosure F D
  have hi : IsIntegral (ringOfIntegers F) w := by
    apply IsIntegral.of_pow hn
    rw [hw]
    exact isIntegral_algebraMap (x := teichmuller F c)
  obtain ⟨x, hx⟩ := (IsIntegralClosure.isIntegral_iff (A := ringOfIntegers D)).mp hi
  have he : x ^ n = algebraMap (ringOfIntegers F) (ringOfIntegers D) (teichmuller F c) := by
    apply Subtype.ext
    rw [Subring.coe_pow]
    change (algebraMap (ringOfIntegers D) D x) ^ n = _
    rw [hx]
    exact hw
  obtain ⟨s, hs⟩ := residue_surjective F D hr (residueMap D x)
  have hsn : s ^ n = c := by
    apply (extensionResidueMap F D).injective
    rw [map_pow, hs, ← map_pow, he, residue_lift]
  have hs₀ : s ≠ 0 := by
    intro h
    exact c.ne_zero (hsn.symm.trans (by rw [h, zero_pow hn.ne']))
  refine ⟨Units.mk0 s hs₀, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hsn), ?_⟩
  have hx' : x = algebraMap (ringOfIntegers F) (ringOfIntegers D) (teichmuller F s) := by
    apply eq_of_pow_eq F D n hp
    · rw [he, ← map_pow, ← map_pow, hsn]
    · rw [residue_lift, hs]
    · rw [← hs]
      exact (map_ne_zero (extensionResidueMap F D)).mpr hs₀
  rw [← hx, hx']
  rfl

end Residue

variable (E D : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Field D] [ValuativeRel D] [TopologicalSpace D]
    [IsNonarchimedeanLocalField D] [Algebra F D] [ValuativeExtension F D] [Module.Finite F D]
    (n : ℕ) (hn : 0 < n) (hp : ¬ residueCharacteristic F ∣ n)
    (hE : Module.finrank F E = n) (hD : Module.finrank F D = n)
    (hrE : residueDegree F E = 1) (hrD : residueDegree F D = 1)
    (u : Eˣ) (v : Dˣ) (t : Fˣ) (a b : (ResidueField F)ˣ)
    (hu : ord E (u : E) = 1)
    (hU : (u : E) ^ n = algebraMap F E ((teichmuller F a : F) * (t : F)))
    (hV : (v : D) ^ n = algebraMap F D ((teichmuller F b : F) * (t : F)))

private def basis (hr : residueDegree F E = 1) (x : Eˣ) (hx : ord E (x : E) = 1) :
    PowerBasis F E := by
  let π : ringOfIntegers E :=
    ⟨(x : E), (ord_nonneg_iff_mem_integer E _).mp (by rw [hx]; exact zero_le_one)⟩
  have hπ : (ValuativeRel.valuation E).IsUniformizer (π : E) :=
    (ord_eq_one_iff_isUniformizer E _).mp hx
  exact PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (π : E))
    (CubicDifferent.field_adjoin_eq_top_of_integer_adjoin_eq_top F E π
      (algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one F E hr π hπ))

include hn hE hrE hu in
theorem minpoly_uniformizer (c : F) (hc : (u : E) ^ n = algebraMap F E c) :
    minpoly F (u : E) = Polynomial.X ^ n - Polynomial.C c := by
  let pb := basis F E hrE u hu
  change minpoly F pb.gen = _
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
    (Polynomial.monic_X_pow_sub_C _ hn.ne')
  · apply minpoly.dvd
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
    exact hc
  rw [Polynomial.natDegree_X_pow_sub_C, pb.natDegree_minpoly, ← pb.finrank, hE]

omit [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
    [ValuativeExtension F D] [Module.Finite F D] in
include hrE hu in
theorem ext_uniformizer {φ ψ : E ≃ₐ[F] D} (h : φ (u : E) = ψ (u : E)) : φ = ψ := by
  have e : φ.toAlgHom = ψ.toAlgHom := (basis F E hrE u hu).algHom_ext h
  exact AlgEquiv.ext fun y => DFunLike.congr_fun e y

omit [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
    [ValuativeExtension F D] in
include hn hE hD hrE hu hU hV in
theorem exists_iso (z : (ResidueField F)ˣ) (hz : z ^ n * b = a) :
    ∃ φ : E ≃ₐ[F] D, φ (u : E) = algebraMap F D (teichmuller F z : F) * (v : D) := by
  let y := algebraMap F D (teichmuller F z : F) * (v : D)
  have hy : y ^ n = algebraMap F D ((teichmuller F a : F) * (t : F)) := by
    unfold y
    rw [mul_pow, hV, ← map_pow, ← map_mul, ← mul_assoc,
      ← hz, Units.val_mul, Units.val_pow_eq_pow_val, map_mul (teichmuller F), map_pow (teichmuller F),
      Subring.coe_mul, Subring.coe_pow]
  let pb := basis F E hrE u hu
  have he : Polynomial.aeval y (minpoly F pb.gen) = 0 := by
    change Polynomial.aeval y (minpoly F (u : E)) = 0
    rw [minpoly_uniformizer F E n hn hE hrE u hu _ hU, map_sub, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C, hy, sub_self]
  let f := pb.lift y he
  have hb : Function.Bijective f :=
    ⟨f.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) (hE.trans hD.symm)).mp f.injective⟩
  exact ⟨AlgEquiv.ofBijective f hb, pb.lift_gen y he⟩

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension F E] [Module.Finite F E] in
include hn hp hrD hU hV in
theorem exists_scale (φ : E ≃ₐ[F] D) :
    ∃ z : (ResidueField F)ˣ, z ^ n * b = a ∧
      φ (u : E) = algebraMap F D (teichmuller F z : F) * (v : D) := by
  have he : (φ (u : E) / (v : D)) ^ n =
      algebraMap F D (teichmuller F (a / b : (ResidueField F)ˣ) : F) := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ v.ne_zero), ← map_pow, hU, φ.commutes, hV,
      ← map_mul, ← mul_assoc, ← Subring.coe_mul, ← map_mul, ← Units.val_mul, div_mul_cancel]
  obtain ⟨z, hz, he'⟩ := exists_residue_root F D n hn hp hrD (a / b) _ he
  exact ⟨z, by rw [hz, div_mul_cancel], (div_eq_iff v.ne_zero).mp he'⟩

include hn hp hE hD hrE hrD hu hU hV in
theorem exists_equiv :
    ∃ e : (E ≃ₐ[F] D) ≃ {z : (ResidueField F)ˣ // z ^ n * b = a},
      ∀ φ, φ (u : E) = algebraMap F D (teichmuller F (e φ).val : F) * (v : D) := by
  choose c hc he using exists_scale F E D n hn hp hrD u v t a b hU hV
  let f : (E ≃ₐ[F] D) → {z : (ResidueField F)ˣ // z ^ n * b = a} := fun φ => ⟨c φ, hc φ⟩
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ heq
      have h : c φ = c ψ := congrArg Subtype.val heq
      apply ext_uniformizer F E D hrE u hu
      rw [he φ, he ψ, h]
    · rintro ⟨z, hz⟩
      obtain ⟨φ, hφ⟩ := exists_iso F E D n hn hE hD hrE u v t a b hu hU hV z hz
      refine ⟨φ, Subtype.ext (Units.ext ?_)⟩
      have he' : teichmuller F (c φ) = teichmuller F z := Subtype.ext
        ((algebraMap F D).injective (mul_right_cancel₀ v.ne_zero ((he φ).symm.trans hφ)))
      simpa only [residueMap_teichmuller] using congrArg (residueMap F) he'
  exact ⟨Equiv.ofBijective f hf, he⟩

/-- Classify the isomorphisms by their effect on the chosen uniformizer. -/
def equiv : (E ≃ₐ[F] D) ≃ {z : (ResidueField F)ˣ // z ^ n * b = a} :=
  (exists_equiv F E D n hn hp hE hD hrE hrD u v t a b hu hU hV).choose

theorem equiv_apply (φ : E ≃ₐ[F] D) :
    φ (u : E) = algebraMap F D
      (teichmuller F (equiv F E D n hn hp hE hD hrE hrD u v t a b hu hU hV φ).val : F) *
      (v : D) :=
  (exists_equiv F E D n hn hp hE hD hrE hrD u v t a b hu hU hV).choose_spec φ

theorem equiv_symm_apply (z : {z : (ResidueField F)ˣ // z ^ n * b = a}) :
    (equiv F E D n hn hp hE hD hrE hrD u v t a b hu hU hV).symm z (u : E) =
      algebraMap F D (teichmuller F z.val : F) * (v : D) := by
  rw [equiv_apply F E D n hn hp hE hD hrE hrD u v t a b hu hU hV, Equiv.apply_symm_apply]

end

end GL3LLC.TamePowerIsomorphisms
