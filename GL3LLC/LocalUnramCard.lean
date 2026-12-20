import GL3LLC.LocalUnramGodement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Matrix and torus cardinalities for the unramified calculation

Reduction of all matrices and of the invertible ones has the same
additive fibers. Invertibility lifts because the residue map is local.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram

noncomputable section
open scoped Matrix Classical

private def split {A B : Type} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Surjective f) : A ≃ B × {x : A // f x = 0} where
  toFun x := (f x, ⟨x - Function.surjInv hf (f x), by rw [map_sub, Function.surjInv_eq hf, sub_self]⟩)
  invFun y := y.2.val + Function.surjInv hf y.1
  left_inv x := sub_add_cancel _ _
  right_inv := by
    rintro ⟨y,⟨z,hz⟩⟩
    ext <;> simp [hz, Function.surjInv_eq hf]

variable {A k : Type} [CommRing A] [Field k]

private theorem onto (f : A →+* k) (hf : Function.Surjective f) :
    Function.Surjective (f.mapMatrix (m := Fin 3)) := by
  intro y
  refine ⟨y.map (Function.surjInv hf), ?_⟩
  ext i j
  exact Function.surjInv_eq hf _

private def liftGL (f : A →+* k) [IsLocalHom f] (hf : Function.Surjective f) :
    GL (Fin 3) A ≃ GL (Fin 3) k × {x : Matrix (Fin 3) (Fin 3) A // f.mapMatrix x = 0} := by
  let e := split (f.mapMatrix (m := Fin 3)) (onto f hf)
  let u (g : GL (Fin 3) k) (x : {x : Matrix (Fin 3) (Fin 3) A // f.mapMatrix x = 0}) :=
    e.symm (g.val, x)
  have hu g x : f.mapMatrix (u g x) = g.val :=
    congrArg Prod.fst (e.apply_symm_apply (g.val,x))
  have hd g x : IsUnit (u g x).det := by
    apply IsUnit.of_map f
    rw [RingHom.map_det, hu]
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  refine {
    toFun := fun g => (Matrix.GeneralLinearGroup.map f g, (e g.val).2)
    invFun := fun y => Matrix.GeneralLinearGroup.mk'' _ (hd y.1 y.2)
    left_inv := fun g => Units.ext (e.symm_apply_apply g.val)
    right_inv := ?_ }
  rintro ⟨g,x⟩
  have h := congrArg Prod.snd (e.apply_symm_apply (g.val,x))
  exact Prod.ext (Units.ext (hu g x)) h

private theorem matrix_card (A : Type) :
    Nat.card (Matrix (Fin 3) (Fin 3) A) = (Nat.card A)^9 := by
  rw [Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem ring_card (M : ℕ) : Nat.card (R F M) = residueCard F ^ M := by
  let O := ringOfIntegers F
  let I := IsLocalRing.maximalIdeal O
  letI := residueFieldFintype F
  change Nat.card (O ⧸ I^M) = _
  rw [← Submodule.cardQuot_apply,
    cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field O), Submodule.cardQuot_apply]
  change Nat.card (ResidueField F) ^ M = _
  rw [Nat.card_eq_fintype_card]
  rfl

theorem group_card {M : ℕ} (hm : 0 < M) :
    let q := residueCard F
    Nat.card (GM F M) = (q^3-1)*((q^3-q)*(q^3-q^2))*q^(9*(M-1)) := by
  letI := residueFieldFintype F
  let q := residueCard F
  have hq : 0 < q := Fintype.card_pos (α := ResidueField F)
  let f : R F M →+* ResidueField F := Ideal.Quotient.factor (Ideal.pow_le_self hm.ne')
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective _
  letI : Nontrivial (R F M) := hf.nontrivial
  letI : IsLocalRing (R F M) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective
  letI : IsLocalHom f := IsLocalHom.of_surjective f hf
  have h := Nat.card_congr (split (f.mapMatrix (m := Fin 3)) (onto f hf))
  rw [Nat.card_prod, matrix_card, matrix_card, ring_card, Nat.card_eq_fintype_card] at h
  let Z := {x : Matrix (Fin 3) (Fin 3) (R F M) // f.mapMatrix x = 0}
  have hz : Nat.card Z = q^(9*(M-1)) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq 9)
    change (q^M)^9 = q^9 * Nat.card Z at h
    rw [← h, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [Nat.card_congr (liftGL f hf), Nat.card_prod, hz, Matrix.card_GL_field]
  simp [Fin.prod_univ_succ, q, residueCard]

theorem group_card_complex {M : ℕ} (hm : 0 < M) :
    let q := (residueCard F : ℂ)
    (Fintype.card (GM F M) : ℂ) = (q^3-1)*((q^3-q)*(q^3-q^2))*q^(9*(M-1)) := by
  letI := residueFieldFintype F
  have hq : 1 < residueCard F := Fintype.one_lt_card (α := ResidueField F)
  have h1 : 1 ≤ residueCard F ^ 3 := (one_lt_pow₀ hq (by decide)).le
  have h2 : residueCard F ≤ residueCard F ^ 3 := Nat.le_self_pow (by decide) _
  have h3 : residueCard F ^ 2 ≤ residueCard F ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  rw [← Nat.card_eq_fintype_card, group_card F hm]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3,
    Nat.cast_one]

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]

theorem torus_card {M : ℕ} (hm : 0 < M) (hres : residueDegree F L = 3) :
    let q := (residueCard F : ℂ)
    (Nat.card (UnitFiltrationQuotient L 0 M (Nat.zero_le _)) : ℂ) =
      (q^3-1)*q^(3*(M-1)) := by
  letI := residueFieldFintype L
  letI := residueFieldFintype F
  have hc : residueCard L = residueCard F ^ 3 := by
    have h : Nat.card (ResidueField L) = Nat.card (ResidueField F) ^ residueDegree F L := by
      rw [residueDegree_eq_finrank_residueField]
      exact Module.natCard_eq_pow_finrank
    rw [hres] at h
    rwa [residueCard, residueCard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have hq : 1 ≤ residueCard L := (Fintype.one_lt_card (α := ResidueField L)).le
  rw [unitFiltrationQuotient_card_zero L hm, Nat.cast_mul, Nat.cast_sub hq, hc]
  simp only [Nat.cast_pow, Nat.cast_one, pow_mul]

end
end GL3LLC.LocalUnram
