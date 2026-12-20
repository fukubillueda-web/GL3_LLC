import GL3LLC.StrictCoordinates

/-!
# Translation in the cubic parameter basis

Translation acts on the unique representatives of degree below three.
The endomorphism sends the parameter basis to the shifted powers.
In the uniformizer basis the same endomorphism gives the matrix acting
on the character model. The transfer estimate controls its distance
from the identity on every fractional ideal.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet Section17IwahoriPowers CubicIwahoriBasis

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m) (hp : ¬ 3 ∣ m)

/-- A uniform lattice shift gives the corresponding Iwahori depth
in the reverse power basis of the uniformizer. -/
theorem matrix_depth (L : Module.End F A.E) (r : ℤ)
    (hL : ∀ d : ℤ, ∀ x ∈ lattice A.E d, L x ∈ lattice A.E (r+d)) :
    InIwahoriPower F r
      (LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer) L) := by
  intro i j
  let b := basis F A.E A.degree A.res A.pi A.uniformizer
  have hj : b j ∈ lattice A.E (2 - (j.val : ℤ)) :=
    (mem_lattice A.E).mpr (ord_basis F A.E A.degree A.res A.pi A.uniformizer j).ge
  have h := (mem_lattice_iff F A.E A.degree A.res A.pi A.uniformizer _ _).mp
    (hL _ _ hj) i
  rw [LinearMap.toMatrixAlgEquiv_apply, show entryDepth r i j =
    (r + (2 - (j.val : ℤ)) + i.val) / 3 by unfold entryDepth; omega]
  exact h

/-- The degree-ordered basis of the parameter, starting with one. -/
noncomputable def translationBasis : Module.Basis (Fin 3) F A.E :=
  let p := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral A.β)
    (CubicMinimalGenerator.adjoin_eq_top F A.E A.degree A.res m hp A.β A.order)
  p.basis.reindex (finCongr (p.finrank.symm.trans A.degree))

theorem translationBasis_apply (i : Fin 3) :
    A.translationBasis hp i = A.β ^ i.val := by
  unfold translationBasis
  dsimp only
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Evaluation at β+c on the quadratic representatives in the parameter basis. -/
noncomputable def translate (c : F) : Module.End F A.E :=
  (A.translationBasis hp).constr F (fun i => (A.β + algebraMap F A.E c) ^ i.val)

theorem translate_pow (c : F) (i : Fin 3) :
    A.translate hp c (A.β ^ i.val) = (A.β + algebraMap F A.E c) ^ i.val := by
  rw [← A.translationBasis_apply hp, translate, Module.Basis.constr_basis]

@[simp] theorem translate_one (c : F) : A.translate hp c 1 = 1 := by
  simpa using A.translate_pow hp c 0

@[simp] theorem translate_beta (c : F) :
    A.translate hp c A.β = A.β + algebraMap F A.E c := by
  simpa using A.translate_pow hp c 1

@[simp] theorem translate_beta_sq (c : F) :
    A.translate hp c (A.β ^ 2) = (A.β + algebraMap F A.E c) ^ 2 :=
  A.translate_pow hp c 2

@[simp] theorem translate_scalar (c d : F) :
    A.translate hp c (algebraMap F A.E d) = algebraMap F A.E d := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, translate_one]

@[simp] theorem translate_zero : A.translate hp 0 = 1 := by
  apply (A.translationBasis hp).ext
  intro i
  rw [translationBasis_apply, translate_pow, map_zero, add_zero]
  rfl

theorem translate_add (c d : F) :
    A.translate hp (c+d) = A.translate hp c * A.translate hp d := by
  apply (A.translationBasis hp).ext
  intro i
  rw [translationBasis_apply, Module.End.mul_apply]
  fin_cases i
  · simp
  · simp [add_assoc]
  · change A.translate hp (c+d) (A.β^2) = A.translate hp c (A.translate hp d (A.β^2))
    have he : (A.β + algebraMap F A.E d)^2 =
        A.β^2 + (2*d) • A.β + algebraMap F A.E (d^2) := by
      rw [Algebra.smul_def, map_mul, map_ofNat, map_pow]
      ring
    rw [translate_beta_sq, translate_beta_sq, he, map_add, map_add, map_add, map_smul,
      translate_beta_sq, translate_beta, translate_scalar, Algebra.smul_def, map_mul,
      map_ofNat, map_pow]
    ring

/-- The upper triangular matrix in the degree-ordered parameter basis. -/
theorem translate_matrix (c : F) :
    LinearMap.toMatrixAlgEquiv (A.translationBasis hp) (A.translate hp c) =
      !![1, c, c^2; 0, 1, 2*c; 0, 0, 1] := by
  let b := A.translationBasis hp
  have h0 : A.translate hp c (b 0) = b 0 := by
    simp [b, translationBasis_apply]
  have h1 : A.translate hp c (b 1) = b 1 + c • b 0 := by
    simp [b, translationBasis_apply, Algebra.smul_def]
  have h2 : A.translate hp c (b 2) = b 2 + (2*c) • b 1 + (c^2) • b 0 := by
    simp [b, translationBasis_apply, Algebra.smul_def, map_ofNat]
    ring
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply]
  change b.repr (A.translate hp c (b j)) i = _
  fin_cases j <;> fin_cases i <;> simp [h0, h1, h2]

/-- Translation in the coordinates of the character model. -/
noncomputable def translation (c : F) : Group3 F :=
  let T := LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer)
  ⟨T (A.translate hp c), T (A.translate hp (-c)),
    by rw [← map_mul, ← translate_add, add_neg_cancel, translate_zero, map_one],
    by rw [← map_mul, ← translate_add, neg_add_cancel, translate_zero, map_one]⟩

theorem translation_val (c : F) :
    (A.translation hp c).val =
      LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer)
        (A.translate hp c) := rfl

theorem translation_inv_val (c : F) :
    ((A.translation hp c)⁻¹).val =
      LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer)
        (A.translate hp (-c)) := rfl

theorem translation_inv (c : F) : (A.translation hp c)⁻¹ = A.translation hp (-c) :=
  Units.ext rfl

theorem translation_add (c d : F) :
    A.translation hp (c+d) = A.translation hp c * A.translation hp d := by
  apply Units.ext
  rw [Units.val_mul, translation_val, translation_val, translation_val, translate_add, map_mul]

variable (c : F) (ℓ : ℤ) (hℓ : 0 < ℓ) (hc : algebraMap F A.E c ∈ lattice A.E (ℓ-m))

include hℓ hc

/-- Translation adds at least the relative depth of the shift to the
depth of the input when taking the difference. -/
theorem translate_sub_mem (j : ℤ) (y : A.E) (hy : y ∈ lattice A.E j) :
    A.translate hp c y - y ∈ lattice A.E (ℓ+j) := by
  let δ := A.β + algebraMap F A.E c
  have hlt : ord A.E A.β < ord A.E (algebraMap F A.E c) := by
    rw [A.order]
    exact (WithTop.coe_lt_coe.mpr (by dsimp only; omega)).trans_le ((mem_lattice A.E).mp hc)
  have hδ : ord A.E δ = ((-(m : ℤ)) : WithTop ℤ) := by
    unfold δ
    rw [ord_add_eq_min A.E hlt.ne, min_eq_left hlt.le, A.order]
  have hsub : InIwahoriPower F (ℓ-m) (A.embed A.β - A.embed δ) := by
    rw [← map_sub, A.layer, show A.β - δ = -algebraMap F A.E c by dsimp [δ]; ring]
    exact neg_mem_lattice A.E hc
  obtain ⟨a, rfl⟩ := StrictLayerTransfer.exists_expansion F A.E A.degree A.res m hp A.β A.order y
  have ht := (StrictLayerTransfer.transfer_sum F A.E A.E A.degree A.res A.embed A.embed
    A.layer A.layer m hp A.β δ A.order hδ ℓ hℓ hsub a j hy).2
  rw [← map_sub, A.layer] at ht
  simp only [map_sum, map_smul, translate_pow]
  simpa only [neg_sub, δ] using neg_mem_lattice A.E ht

/-- The corresponding translation matrix is congruent to one. -/
theorem translation_depth :
    InIwahoriPower F ℓ ((A.translation hp c).val - 1) := by
  have ht := A.matrix_depth (A.translate hp c - 1) ℓ (A.translate_sub_mem hp c ℓ hℓ hc)
  rwa [map_sub, map_one, ← translation_val] at ht

end GL3LLC.CubicParameter
