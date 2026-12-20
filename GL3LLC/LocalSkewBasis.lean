import GL3LLC.LocalSkewReduction

/-!
# Realization of the skew coordinates as endomorphisms

The first row of the conjugating matrix is an integral basis. Multiplication
is ordinary field multiplication and the permutation generator acts by
the chosen Galois automorphism. The same proof applies after reduction.
-/

namespace GL3LLC.LocalUnram.Skew.Frame

noncomputable section
open scoped Matrix

variable {A B : Type} [CommRing A] [CommRing B] (D : Frame A B)

def columns (x : Fin 3 → A) : Matrix3 A := Matrix.of fun i _ => x i

def expand (x : Fin 3 → A) := D.V.val * D.i.mapMatrix (columns x)

def read (x : Fin 3 → A) : B := D.expand x 0 0

theorem read_col (x : Fin 3 → A) (i j : Fin 3) : D.expand x i j = D.expand x i 0 := rfl

theorem expand_rows (x : Fin 3 → A) :
    D.σ.toRingHom.mapMatrix (D.expand x) = cycle B * D.expand x := by
  rw [expand,map_mul,D.rows,D.matrix_fixed,mul_assoc]

theorem expand_first (x : Fin 3 → A) :
    D.expand x 1 0 = D.σ (D.read x) := by
  have h := congrArg (fun m => m 0 0) (D.expand_rows x)
  simpa [cycle,Matrix.mul_apply,Fin.sum_univ_succ,read] using h.symm

theorem expand_second (x : Fin 3 → A) :
    D.expand x 2 0 = D.σ (D.σ (D.read x)) := by
  have h := congrArg (fun m => m 1 0) (D.expand_rows x)
  rw [← expand_first]
  simpa [cycle,Matrix.mul_apply,Fin.sum_univ_succ] using h.symm

theorem read_injective : Function.Injective D.read := by
  intro x y h
  have he : D.expand x = D.expand y := by
    ext i j
    rw [read_col _ _ i j,read_col _ y i j]
    fin_cases i
    · exact h
    · exact (D.expand_first x).trans ((congrArg D.σ h).trans (D.expand_first y).symm)
    · exact (D.expand_second x).trans
        ((congrArg (fun z => D.σ (D.σ z)) h).trans (D.expand_second y).symm)
  have hc := D.V.isUnit.mul_left_cancel he
  exact funext fun i => D.inj (congrArg (fun m => m i 0) hc)

theorem expand_mul (X : Matrix3 A) (x : Fin 3 → A) :
    D.expand (X *ᵥ x) = D.split X * D.expand x := by
  have h : columns (X *ᵥ x) = X * columns x := rfl
  rw [expand, h, map_mul, expand, ← mul_assoc, ← D.split_mul,mul_assoc]

theorem read_mult (t : B) (x : Fin 3 → A) :
    D.read (D.mult t *ᵥ x) = t * D.read x := by
  rw [read,expand_mul,split_mult]
  simp [diag,Matrix.mul_apply,Fin.sum_univ_succ,read]

theorem read_twist (x : Fin 3 → A) :
    D.read (D.twist *ᵥ x) = D.σ (D.read x) := by
  rw [read,expand_mul,split_twist]
  simpa [cycle,Matrix.mul_apply,Fin.sum_univ_succ] using D.expand_first x

theorem read_bijective (h : D.V.val 0 0 = 1) : Function.Bijective D.read := by
  refine ⟨D.read_injective,?_⟩
  intro t
  have h₁ : D.read ![1,0,0] = 1 := by
    simp [read,expand,Matrix.mul_apply,Fin.sum_univ_succ,columns,h]
  exact ⟨D.mult t *ᵥ ![1,0,0],by rw [read_mult,h₁,mul_one]⟩

theorem read_linear (x y : Fin 3 → A) (a : A) :
    D.read (x + a • y) = D.read x + D.i a * D.read y := by
  change (∑ j, D.V.val 0 j * D.i (x j + a * y j)) =
    (∑ j, D.V.val 0 j * D.i (x j)) + D.i a * ∑ j, D.V.val 0 j * D.i (y j)
  simp [map_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]

theorem read_action (a b c : B) (x : Fin 3 → A) :
    D.read ((D.mult a + D.mult b * D.twist + D.mult c * D.twist^2) *ᵥ x) =
      a * D.read x + b * D.σ (D.read x) + c * D.σ (D.σ (D.read x)) := by
  have h (u v : Fin 3 → A) : D.read (u+v) = D.read u + D.read v := by
    simpa using D.read_linear u v 1
  rw [Matrix.add_mulVec,Matrix.add_mulVec,h,h,pow_two,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,read_mult,read_mult,read_mult,
    read_twist,read_twist,read_twist]

end
end GL3LLC.LocalUnram.Skew.Frame

