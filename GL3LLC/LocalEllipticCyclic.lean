import GL3LLC.LocalUnramResidues
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases

namespace GL3LLC.LocalUnram.EllipticCoord

noncomputable section
open Polynomial Matrix
open scoped Classical

variable {k A : Type} [Field k] [CommRing A]

theorem regular_iff_rootless (X : Matrix3 k) :
    irreducibleResidue k X ↔ ∀ a, ¬ X.charpoly.IsRoot a := by
  simp_rw [← Matrix.charpoly_toLin' X, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h a ha
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    exact hv.2 (h v a hv.apply_eq_smul)
  · intro h v a hv
    by_contra hn
    exact h a (Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr hv, hn⟩)

theorem regular_irreducible {X : Matrix3 k} (h : irreducibleResidue k X) :
    Irreducible X.charpoly :=
  irreducible_of_degree_le_three_of_not_isRoot (by simp [Matrix.charpoly_natDegree_eq_dim])
    ((regular_iff_rootless X).mp h)

/-- The Krylov matrix whose columns are e₀, Xe₀ and X²e₀. -/
def krylov (X : Matrix3 A) : Matrix3 A := Matrix.of fun i j => (X ^ (j : ℕ)) i 0

theorem krylov_det {X : Matrix3 k} (h : irreducibleResidue k X) :
    (krylov X).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let f : k[X] := C (v 0) + C (v 1) * Polynomial.X + C (v 2) * Polynomial.X ^ 2
  have hf : f ≠ 0 := by
    intro he
    apply hv
    funext i
    have e := congrArg (fun p : k[X] => p.coeff i.val) he
    fin_cases i <;> simpa [f, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] using e
  have hdeg : f.natDegree ≤ 2 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  obtain ⟨p, q, hpq⟩ := (regular_irreducible h).coprime_iff_not_dvd.mpr
    (show ¬ X.charpoly ∣ f from fun hd => by
      have hd' := (natDegree_le_of_dvd hd hf).trans hdeg
      simp [charpoly_natDegree_eq_dim] at hd')
  have ha : aeval X q * aeval X f = 1 := by
    simpa [map_add, map_mul, Matrix.aeval_self_charpoly] using congrArg (aeval X) hpq
  have hz : ∀ i, aeval X f i 0 = 0 := by
    intro i
    have e := congrFun hk i
    simp only [f, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp [krylov, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e ⊢
    linear_combination e
  have hb := congrArg (fun Y : Matrix3 k => Y 0 0) ha
  simp [Matrix.mul_apply, hz] at hb

theorem krylov_unit (ρ : A →+* k) [IsLocalHom ρ] {X : Matrix3 A}
    (h : irreducibleResidue k (ρ.mapMatrix X)) : IsUnit (krylov X) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply IsUnit.of_map ρ
  rw [RingHom.map_det]
  have he : ρ.mapMatrix (krylov X) = krylov (ρ.mapMatrix X) := by
    ext i j
    change ρ.mapMatrix (X ^ (j : ℕ)) i 0 = (ρ.mapMatrix X ^ (j : ℕ)) i 0
    rw [map_pow]
  rw [he]
  exact isUnit_iff_ne_zero.mpr (krylov_det h)

private def companion (p : A[X]) : Matrix3 A :=
  !![0, 0, -p.coeff 0; 1, 0, -p.coeff 1; 0, 1, -p.coeff 2]

private theorem krylov_intertwine [Nontrivial A] (X : Matrix3 A) :
    X * krylov X = krylov X * companion X.charpoly := by
  have hd : X.charpoly.natDegree = 3 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hm : X.charpoly.coeff 3 = 1 := by
    simpa only [hd] using (X.charpoly_monic.coeff_natDegree)
  have h := X.aeval_self_charpoly
  rw [as_sum_range_C_mul_X_pow X.charpoly, hd] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, map_add,
    map_mul, map_pow, aeval_X, aeval_C, hm, map_one, one_mul, pow_zero, pow_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_one] at h
  ext i j
  have hj : (X * krylov X) i j = (X ^ ((j:ℕ) + 1)) i 0 := by
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [hj]
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, companion, krylov]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, companion, krylov]
  · have hi := congrArg (fun Y : Matrix3 A => Y i 0) h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hi
    simp [Matrix.mul_apply, Fin.sum_univ_succ, companion, krylov]
    linear_combination hi

theorem conjugate_of_charpoly [Nontrivial A] (ρ : A →+* k) [IsLocalHom ρ]
    {X Y : (Matrix3 A)ˣ} (hx : irreducibleResidue k (ρ.mapMatrix X.val))
    (he : X.val.charpoly = Y.val.charpoly) :
    ∃ g : (Matrix3 A)ˣ, g * X * g⁻¹ = Y := by
  have hy : irreducibleResidue k (ρ.mapMatrix Y.val) := by
    rw [regular_iff_rootless] at hx ⊢
    change ∀ a, ¬ (Y.val.map ρ).charpoly.IsRoot a
    rw [Matrix.charpoly_map, ← he, ← Matrix.charpoly_map]
    exact hx
  let b := (krylov_unit ρ hx).unit
  let c := (krylov_unit ρ hy).unit
  refine ⟨c*b⁻¹, ?_⟩
  have hb : (b⁻¹).val * X.val * b.val = companion Y.val.charpoly := by
    rw [mul_assoc, show X.val * b.val = b.val * companion X.val.charpoly from
      krylov_intertwine X.val, ← mul_assoc, Units.inv_mul, one_mul, he]
  have hbc : c * b⁻¹ * X * b = Y * c := by
    apply Units.ext
    simp only [Units.val_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc _ X.val b.val, hb]
    exact (krylov_intertwine Y.val).symm
  rw [_root_.mul_inv_rev, _root_.inv_inv, ← mul_assoc, hbc, mul_assoc, _root_.mul_inv_cancel, mul_one]

end
end GL3LLC.LocalUnram.EllipticCoord
