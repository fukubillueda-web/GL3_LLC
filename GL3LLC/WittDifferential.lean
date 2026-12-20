import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The differential of Witt vectors

Differentiate the n-th ghost component over the universal integral
polynomial ring and cancel the factor 3^n there. The universal derivation
then specializes to any relative or absolute derivation, including those
on characteristic-three algebras.
-/

namespace GL3LLC.WittDifferential

noncomputable section

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M]
  (δ : Derivation R A M) (n : ℕ)

/-- Differential at Witt length n+1, written on the full Witt ring. -/
def D (x : WittVector 3 A) : M :=
  ∑ i ∈ Finset.range (n + 1), x.coeff i ^ (3 ^ (n - i) - 1) • δ (x.coeff i)

theorem D_congr (x y : WittVector 3 A) (h : ∀ i ≤ n, x.coeff i = y.coeff i) :
    D δ n x = D δ n y := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- The differential of the ghost polynomial contains the factor 3^n
before any reduction of the coefficients. -/
theorem ghost_differential (x : WittVector 3 A) :
    δ (WittVector.ghostComponent n x) = (3 : A) ^ n • D δ n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, D, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [← Nat.cast_pow, δ.leibniz, δ.map_natCast, smul_zero, add_zero, δ.leibniz_pow,
    ← Nat.cast_smul_eq_nsmul A (3 ^ (n - i)), smul_smul, ← Nat.cast_mul,
    ← pow_add, Nat.add_sub_of_le hin, Nat.cast_pow, Nat.cast_ofNat]

private abbrev P := MvPolynomial (Bool × ℕ) ℤ

/-- Cancellation takes place in a free module over an integral domain,
so it makes no assumptions on the eventual coefficient ring. -/
private theorem universal (x y : WittVector 3 P) :
    D (KaehlerDifferential.D ℤ P) n (x + y) =
      D (KaehlerDifferential.D ℤ P) n x + D (KaehlerDifferential.D ℤ P) n y := by
  apply smul_right_injective _ (show (3 : P) ^ n ≠ 0 by
    exact pow_ne_zero _ (by norm_num))
  dsimp only
  rw [smul_add, ← ghost_differential, ← ghost_differential, ← ghost_differential, map_add, map_add]

private theorem specialize (f : P →+* A) (x y : WittVector 3 P) :
    D δ n (WittVector.map f (x + y)) =
      D δ n (WittVector.map f x) + D δ n (WittVector.map f y) := by
  letI : Algebra P A := f.toAlgebra
  letI : Module P M := Module.compHom M f
  letI : IsScalarTower P A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let d := (δ.restrictScalars ℤ).compAlgebraMap P
  have he (t : WittVector 3 P) :
      d.liftKaehlerDifferential (D (KaehlerDifferential.D ℤ P) n t) =
        D δ n (WittVector.map f t) := by
    simp only [D, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D,
      WittVector.map_coeff, ← map_pow]
    rfl
  rw [← he, ← he, ← he, universal, map_add]

/-- Additivity is for Witt addition. In particular the identity applies
over any algebra in characteristic three. -/
theorem D_add (x y : WittVector 3 A) :
    D δ n (x + y) = D δ n x + D δ n y := by
  let f : P →+* A :=
    (MvPolynomial.aeval fun j : Bool × ℕ => if j.1 then x.coeff j.2 else y.coeff j.2).toRingHom
  let X (b : Bool) : WittVector 3 P := WittVector.mk 3 fun i => MvPolynomial.X (b, i)
  have hx : WittVector.map f (X true) = x := by
    ext i
    simp only [WittVector.map_coeff, X, WittVector.coeff_mk, f, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.aeval_X, if_true]
  have hy : WittVector.map f (X false) = y := by
    ext i
    simp only [WittVector.map_coeff, X, WittVector.coeff_mk, f, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.aeval_X, Bool.false_eq_true, if_false]
  simpa only [map_add, hx, hy] using specialize δ n f (X true) (X false)

theorem D_zero : D δ n 0 = 0 := by
  simp [D]

/-- The first n+1 coefficients suffice. -/
theorem D_truncate (x : WittVector 3 A) :
    D δ n ((WittVector.truncate (n+1) x).out) = D δ n x := by
  apply D_congr
  intro i hi
  let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (TruncatedWittVector.coeff_out _ j).trans (WittVector.coeff_truncate x j)

/-- The additive homomorphism on the actual truncated Witt ring of length n+1. -/
def truncatedD : TruncatedWittVector 3 (n+1) A →+ M where
  toFun x := D δ n x.out
  map_zero' := by
    simpa only [map_zero, D_zero] using D_truncate δ n (0 : WittVector 3 A)
  map_add' := by
    intro x y
    obtain ⟨x,rfl⟩ := WittVector.truncate_surjective 3 (n+1) A x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective 3 (n+1) A y
    rw [← map_add, D_truncate, D_truncate, D_truncate, D_add]

@[simp] theorem truncatedD_truncate (x : WittVector 3 A) :
    truncatedD δ n (WittVector.truncate (n+1) x) = D δ n x :=
  D_truncate δ n x

theorem truncatedD_apply (x : TruncatedWittVector 3 (n+1) A) :
    truncatedD δ n x =
      ∑ i : Fin (n+1), x.coeff i ^ (3 ^ (n - i.val) - 1) • δ (x.coeff i) := by
  obtain ⟨t,rfl⟩ := WittVector.truncate_surjective 3 (n+1) A x
  rw [truncatedD_truncate, D, ← Fin.sum_univ_eq_sum_range]
  simp only [WittVector.coeff_truncate]

theorem truncatedD_add (x y : TruncatedWittVector 3 (n+1) A) :
    truncatedD δ n (x + y) = truncatedD δ n x + truncatedD δ n y :=
  map_add _ x y

end
end GL3LLC.WittDifferential
