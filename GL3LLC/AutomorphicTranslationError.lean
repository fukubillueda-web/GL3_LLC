import GL3LLC.AutomorphicTranslation
import GL3LLC.MixedDepressed

/-!
# Rank-one error of translation for the depressed cubic

Translation followed by multiplication differs from multiplication by
the shifted parameter followed by translation only on the last basis
vector. We compute its depth in the uniformizer basis and its trace
against the quadratic test elements.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet Section17IwahoriPowers CubicIwahoriBasis

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m) (hp : ¬ 3 ∣ m)

/-- The depressed cubic evaluated at the shifted parameter. -/
noncomputable def translationDefect (N s c : F) : A.E :=
  (A.β + algebraMap F A.E c)^3 + algebraMap F A.E s * (A.β + algebraMap F A.E c) -
    algebraMap F A.E N

theorem translation_coord (d : F) :
    ((A.translationBasis hp).coord 2).comp (A.translate hp d) =
      (A.translationBasis hp).coord 2 := by
  apply (A.translationBasis hp).ext
  intro i
  have h := congrArg (fun X => X 2 i) (A.translate_matrix hp d)
  rw [LinearMap.toMatrixAlgEquiv_apply] at h
  rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, h]
  fin_cases i <;> simp

variable (N s : F) (hA : A.Depressed N s) (c : F)

include hA

private theorem translate_error_aux :
    A.translate hp c * Algebra.lmul F A.E A.β -
      (Algebra.lmul F A.E A.β + algebraMap F (Module.End F A.E) c) * A.translate hp c =
    ((A.translationBasis hp).coord 2).smulRight (-A.translationDefect N s c) := by
  apply (A.translationBasis hp).ext
  intro i
  change A.translate hp c (A.β * (A.translationBasis hp i)) -
    (A.β * A.translate hp c (A.translationBasis hp i) + c • A.translate hp c (A.translationBasis hp i)) =
    ((A.translationBasis hp).repr (A.translationBasis hp i) 2) • (-A.translationDefect N s c)
  rw [Module.Basis.repr_self, A.translationBasis_apply, Algebra.smul_def]
  fin_cases i
  · simp
  · simp [← pow_two]
    ring
  · have he : A.β^3 = algebraMap F A.E N - s • A.β := by
      rw [Algebra.smul_def]
      exact eq_sub_of_add_eq hA
    simp only [Fin.isValue, Fin.reduceFinMk, Finsupp.single_eq_same, one_smul]
    rw [← pow_succ', he, map_sub, map_smul, translate_scalar, translate_beta,
      translate_beta_sq, Algebra.smul_def, translationDefect]
    ring

/-- The rank-one error in the uniformizer basis. -/
theorem translation_error :
    (A.translation hp c).val * A.matrix * ((A.translation hp c)⁻¹).val -
      (A.matrix + algebraMap F (Mat F) c) =
    LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer)
      (((A.translationBasis hp).coord 2).smulRight (-A.translationDefect N s c)) := by
  let f := (A.translationBasis hp).coord 2
  have hmul : (f.smulRight (-A.translationDefect N s c) : Module.End F A.E) *
      A.translate hp (-c) = f.smulRight (-A.translationDefect N s c) := by
    ext x
    change f (A.translate hp (-c) x) • (-A.translationDefect N s c) = f x • (-A.translationDefect N s c)
    rw [← LinearMap.comp_apply, show f.comp (A.translate hp (-c)) = f from A.translation_coord hp _]
  have h := congrArg (fun L : Module.End F A.E => L * A.translate hp (-c))
    (A.translate_error_aux hp N s hA c)
  rw [sub_mul, mul_assoc (_+_) _ _, ← A.translate_add, add_neg_cancel, A.translate_zero,
    mul_one, hmul] at h
  have he := congrArg (LinearMap.toMatrixAlgEquiv
    (basis F A.E A.degree A.res A.pi A.uniformizer)) h
  rw [map_sub, map_mul, map_mul, map_add, AlgEquiv.commutes] at he
  exact he

/-- Depth of the error in terms of the value of the cubic. -/
theorem translation_error_depth (r : ℤ)
    (h : A.translationDefect N s c ∈ lattice A.E (r - 3 * (m : ℤ))) :
    InIwahoriPower F (r - m)
      ((A.translation hp c).val * A.matrix * ((A.translation hp c)⁻¹).val -
        (A.matrix + algebraMap F (Mat F) c)) := by
  rw [A.translation_error hp N s hA c]
  apply A.matrix_depth
  intro d x hx
  let b := A.translationBasis hp
  have hsum : (∑ i : Fin 3, b.repr x i • A.β ^ i.val) = x := by
    simpa only [b, A.translationBasis_apply] using b.sum_repr x
  have hlast : b.repr x 2 • A.β^2 ∈ lattice A.E d :=
    StrictLayerTransfer.terms_mem F A.E A.degree A.res m hp A.β A.order
      (fun i => b.repr x i) d (hsum.symm ▸ hx) 2
  have hβ : A.β ≠ 0 := (ord_ne_top_iff A.E).mp (by rw [A.order]; exact WithTop.coe_ne_top)
  have hβ2 : ord A.E (A.β^2) = ((-2*(m:ℤ) : ℤ) : WithTop ℤ) := by
    rw [pow_two, ord_mul, A.order, show -2*(m:ℤ) = -m + -(m:ℤ) by omega,
      WithTop.coe_add]
    norm_cast
  have hscaled : -A.translationDefect N s c / A.β^2 ∈ lattice A.E (r-m) := by
    rw [div_mem_lattice_iff A.E _ _ (-2*(m:ℤ)) _ hβ2,
      show -2*(m:ℤ)+(r-m) = r-3*m by omega]
    exact neg_mem_lattice A.E h
  have ht := mul_mem_lattice A.E hscaled hlast
  rw [mul_smul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hβ)] at ht
  exact ht

/-- Companion matrix in the degree-ordered basis. -/
theorem translation_beta_matrix :
    LinearMap.toMatrixAlgEquiv (A.translationBasis hp) (Algebra.lmul F A.E A.β) =
      !![0, 0, N; 1, 0, -s; 0, 1, 0] := by
  let b := A.translationBasis hp
  have h0 : A.β * b 0 = b 1 := by simp [b, translationBasis_apply]
  have h1 : A.β * b 1 = b 2 := by simp [b, translationBasis_apply, pow_two]
  have h2 : A.β * b 2 = N • b 0 - s • b 1 := by
    simp only [b, translationBasis_apply, Fin.val_two, Fin.val_one, Fin.val_zero,
      pow_one, pow_zero, Algebra.smul_def, mul_one, ← pow_succ']
    exact eq_sub_of_add_eq hA
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply]
  change b.repr (A.β * b j) i = _
  fin_cases j <;> fin_cases i <;> simp [h0, h1, h2]

omit hA [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem trace_computation (z : F) :
    let M := !![0, 0, N; 1, 0, -s; 0, 1, 0]
    let C (d : F) := !![1, d, d^2; 0, 1, 2*d; 0, 0, 1]
    let Y := 1 + z • M^2
    Matrix.trace (M * (C (-c) * Y * C c - Y)) = -z * c^3 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
    pow_two, Matrix.vecMul, dotProduct]
  ring

/-- Pairing the conjugation difference with the parameter leaves the
cubic term in the shift. -/
theorem translation_test_trace (z : F) :
    Matrix.trace (A.matrix * (((A.translation hp c)⁻¹).val *
      A.embed (1 + algebraMap F A.E z * A.β^2) * (A.translation hp c).val -
        A.embed (1 + algebraMap F A.E z * A.β^2))) = -z * c^3 := by
  let M := Algebra.lmul F A.E A.β
  let Y := Algebra.lmul F A.E (1 + algebraMap F A.E z * A.β^2)
  have hY : Y = 1 + z • M^2 := by
    unfold Y M
    rw [← Algebra.smul_def, map_add, map_one, map_smul, map_pow]
  let L := M * (A.translate hp (-c) * Y * A.translate hp c - Y)
  let b := basis F A.E A.degree A.res A.pi A.uniformizer
  have heq : Matrix.trace (LinearMap.toMatrixAlgEquiv b L) =
      Matrix.trace (LinearMap.toMatrixAlgEquiv (A.translationBasis hp) L) :=
    (LinearMap.trace_eq_matrix_trace F b L).symm.trans
      (LinearMap.trace_eq_matrix_trace F (A.translationBasis hp) L)
  have hval : Matrix.trace (LinearMap.toMatrixAlgEquiv (A.translationBasis hp) L) = -z * c^3 := by
    unfold L
    rw [hY, map_mul, map_sub, map_mul, map_mul, map_add, map_one, map_smul, map_pow,
      A.translate_matrix, A.translate_matrix]
    unfold M
    rw [A.translation_beta_matrix hp N s hA]
    exact trace_computation N s c z
  have htr := heq.trans hval
  unfold L at htr
  rw [map_mul, map_sub, map_mul, map_mul] at htr
  exact htr

end GL3LLC.CubicParameter
