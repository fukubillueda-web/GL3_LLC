import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Frobenius on a cycle of residue-field summands

The return operator acts on one summand. Rotating the summands permutes
a product basis by one cycle for each basis element of that summand.
This computes both the signed determinant and the ratio of determinants
at a nonzero critical point of a polynomial phase.
-/

namespace GL3LLC.Fourier.ResidueBlock

open Module

noncomputable section

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The Frobenius operator on an f-cycle of conjugate summands. -/
def cyc (f : ℕ) (A : Module.End k V) : Module.End k (Fin f → V) :=
  (LinearMap.pi fun i : Fin f =>
      (if i.val = 0 then A else LinearMap.id).comp (LinearMap.proj i)).comp
    (LinearMap.funLeft k V (finRotate f).symm)

theorem cyc_apply (f : ℕ) (A : Module.End k V) (w : Fin f → V) (i : Fin f) :
    cyc f A w i = (if i.val = 0 then A else LinearMap.id) (w ((finRotate f).symm i)) :=
  rfl

@[simp] theorem cyc_zero {n : ℕ} (A : Module.End k V) (w : Fin (n+1) → V) :
    cyc (n+1) A w 0 = A (w (Fin.last n)) := by
  simp only [cyc_apply, Fin.val_zero, if_true,
    (finRotate (n+1)).symm_apply_eq.mpr finRotate_last.symm]

@[simp] theorem cyc_succ {n : ℕ} (A : Module.End k V) (w : Fin (n+1) → V) (i : Fin n) :
    cyc (n+1) A w i.succ = w i.castSucc := by
  have hi : (finRotate (n+1)).symm i.succ = i.castSucc :=
    (finRotate (n+1)).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm
  simp [cyc_apply, hi]

variable [FiniteDimensional k V]

private theorem det_rotate (f : ℕ) :
    LinearMap.det (LinearMap.funLeft k V (finRotate f).symm) =
      (-1 : k) ^ ((f-1) * finrank k V) := by
  let b := finBasis k V
  let B : Basis (Fin f × Fin (finrank k V)) k (Fin f → V) :=
    (Pi.basis (fun _ : Fin f => b)).reindex (Equiv.sigmaEquivProd _ _)
  let σ : Equiv.Perm (Fin f × Fin (finrank k V)) :=
    Equiv.prodCongrLeft (fun _ => finRotate f)
  let P := LinearMap.funLeft k V (finRotate f).symm
  have hb (i : Fin f) (j : Fin (finrank k V)) : B (i,j) = Pi.single i (b j) := by
    unfold B
    rw [Basis.reindex_apply, Pi.basis_apply]
    rfl
  have hP : P ∘ B = B ∘ σ := by
    funext ⟨i,j⟩ t
    change P (B (i,j)) t = B ((finRotate f) i,j) t
    rw [hb, hb]
    change (Pi.single i (b j) : Fin f → V) ((finRotate f).symm t) = _
    simp only [Pi.single_apply, (finRotate f).symm_apply_eq]
  have hd := B.det_comp P B
  rw [hP, AlternatingMap.map_perm, B.det_self, mul_one, Units.smul_def,
      zsmul_eq_mul, mul_one] at hd
  change LinearMap.det P = _
  rw [← hd]
  simp only [σ, Equiv.Perm.sign_prodCongrLeft, sign_finRotate, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Units.val_pow_eq_pow_val]
  simp [pow_mul]

variable (f : ℕ) (hf : 0 < f) (A : Module.End k V)

include hf

theorem det_cyc : LinearMap.det (cyc f A) =
    (-1 : k) ^ ((f-1) * finrank k V) * LinearMap.det A := by
  rw [cyc, LinearMap.det_comp, LinearMap.det_pi, det_rotate, mul_comm]
  congr 1
  rw [Finset.prod_eq_single (⟨0, hf⟩ : Fin f)]
  · simp
  · intro i _ hi
    rw [if_neg (show i.val ≠ 0 from fun h => hi (Fin.ext h)), LinearMap.det_id]
  · simp

/-- The determinant of negative Frobenius is unchanged by residue-field
induction, for every positive residue degree. -/
theorem det_neg_cyc : LinearMap.det (-cyc f A) = LinearMap.det (-A) := by
  rw [← neg_one_smul k (cyc f A), ← neg_one_smul k A,
    LinearMap.det_smul, LinearMap.det_smul, det_cyc f hf, finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_assoc, ← pow_add, ← add_mul]
  have he : f + (f - 1) = 2 * (f - 1) + 1 := by omega
  rw [he, pow_mul, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

/-- A scalar on the return map occurs once per dimension of the
original summand, independent of the length of the cycle. -/
theorem det_cyc_smul (η : k) :
    LinearMap.det (cyc f (η • A)) = η ^ finrank k V * LinearMap.det (cyc f A) := by
  rw [det_cyc f hf, det_cyc f hf, LinearMap.det_smul, mul_left_comm]

theorem det_cyc_ne_zero (hA : LinearMap.det A ≠ 0) :
    LinearMap.det (cyc f A) ≠ 0 := by
  rw [det_cyc f hf]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hA

theorem det_cyc_smul_div (hA : LinearMap.det A ≠ 0) (η : k) :
    LinearMap.det (cyc f (η • A)) / LinearMap.det (cyc f A) = η ^ finrank k V := by
  rw [det_cyc_smul f hf, mul_div_cancel_right₀ _ (det_cyc_ne_zero f hf A hA)]

/-- The common Frobenius block, including the permutation sign, cancels
between two unramified twists at the same branch. -/
theorem det_cyc_ratio (hA : LinearMap.det A ≠ 0) (η ξ : k) :
    LinearMap.det (cyc f (η • A)) / LinearMap.det (cyc f (ξ • A)) =
      (η / ξ) ^ finrank k V := by
  rw [det_cyc_smul f hf, det_cyc_smul f hf, div_pow,
    mul_div_mul_right _ _ (det_cyc_ne_zero f hf A hA)]

end

end GL3LLC.Fourier.ResidueBlock
