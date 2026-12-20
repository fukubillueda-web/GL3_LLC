import GL3LLC.AffineCharacter
import GL3LLC.LaurentConstants

/-!
# Frobenius values of rank-one Weil sheaves

Separate an unrestricted constant Frobenius scalar from a continuous
character of the arithmetic fundamental group. The scalar can be
normalized at a rational point by pulling back along its constant map.
Detection then works without requiring that a chosen unramified twist
have bounded powers in the coefficient topology.
-/

open Polynomial
namespace GL3LLC.AffineEtale
open LaurentConstants
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {B : Type*}
  [CommGroup B] [TopologicalSpace B]

abbrev Values (k : Type) [Field k] (B : Type*) :=
  ∀ (L : Type) [Field L] [Finite L] [CharP L 3], (k[X] →+* L) → B

def WeilLine (v : Values k B) : Prop :=
  ∃ (a : B) (χ : Character (genericPoint k[X]) B),
    ∀ (L : Type) [Field L] [Finite L] [CharP L 3] (y : k[X] →+* L),
      v L y = a ^ constDegree (y.comp C) * χ.value y

variable {L : Type} [Field L] [Finite L]

omit [Finite k] [CharP k 3] in
theorem card_const (f : k →+* L) : Nat.card L = Nat.card k ^ constDegree f := by
  letI := f.toAlgebra
  exact Module.natCard_eq_pow_finrank

omit [Finite k] [CharP k 3] in
theorem degree_eval (z : k) :
    constDegree ((evalRingHom z).comp (C : k →+* k[X])) = 1 := by
  have he : (evalRingHom z).comp (C : k →+* k[X]) = algebraMap k k := by
    ext c
    exact eval_C
  rw [he,constDegree_algebraMap, Module.finrank_self]

namespace WeilLine

variable {v w : Values k B}

omit [Finite k] [CharP k 3] in
theorem of_character (χ : Character (genericPoint k[X]) B) :
    WeilLine (fun _ _ _ _ y => χ.value y) :=
  ⟨1,χ,fun _ _ _ _ _ => by rw [one_pow,one_mul]⟩

omit [Finite k] [CharP k 3] in
theorem constant (a : B) :
    WeilLine (k := k) (fun _ _ _ _ y => a ^ constDegree (y.comp C)) :=
  ⟨a,⟨1,continuous_const⟩,fun _ _ _ _ _ => (mul_one _).symm⟩

variable [IsTopologicalGroup B]

omit [Finite k] [CharP k 3] in
theorem mul (hv : WeilLine v) (hw : WeilLine w) :
    WeilLine (k := k) (fun L _ _ _ y => v L y * w L y) := by
  obtain ⟨a,χ,hχ⟩ := hv
  obtain ⟨b,ψ,hψ⟩ := hw
  refine ⟨a*b,χ.tensor ψ,?_⟩
  intro L _ _ _ y
  dsimp only
  rw [hχ,hψ,mul_pow,Character.value_tensor,mul_mul_mul_comm]

omit [Finite k] [CharP k 3] in
theorem inv (hv : WeilLine v) :
    WeilLine (k := k) (fun L _ _ _ y => (v L y)⁻¹) := by
  obtain ⟨a,χ,hχ⟩ := hv
  refine ⟨a⁻¹,χ.dual,?_⟩
  intro L _ _ _ y
  dsimp only
  rw [hχ,Character.value_dual,inv_pow,mul_inv]

omit [Finite k] [CharP k 3] [IsTopologicalGroup B] in
theorem congr (hv : WeilLine v)
    (he : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K), v K y = w K y) :
    WeilLine w := by
  obtain ⟨a,χ,h⟩ := hv
  exact ⟨a,χ,fun K _ _ _ y => (he K y).symm.trans (h K y)⟩

omit [Finite k] [CharP k 3] in
theorem pow (hv : WeilLine v) (n : ℕ) :
    WeilLine (k := k) (fun L _ _ _ y => v L y ^ n) := by
  induction n with
  | zero =>
    apply (constant (k := k) (1 : B)).congr
    intros
    simp
  | succ n ih =>
    apply (ih.mul hv).congr
    exact fun _ _ _ _ _ => (pow_succ _ _).symm

omit [Finite k] [CharP k 3] in
theorem zpow (hv : WeilLine v) (n : ℤ) :
    WeilLine (k := k) (fun L _ _ _ y => v L y ^ n) := by
  cases n with
  | ofNat n =>
    apply (hv.pow n).congr
    intros
    simp
  | negSucc n =>
    apply (hv.pow (n+1)).inv.congr
    intros
    simp [zpow_negSucc]

theorem normalize (hv : WeilLine v) (z : k) :
    ∃ χ : Character (genericPoint k[X]) B,
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        v K y = v k (evalRingHom z) ^ constDegree (y.comp C) * χ.value y := by
  obtain ⟨a,χ,hχ⟩ := hv
  refine ⟨χ.tensor (χ.pull (C.comp (evalRingHom z)) _).dual,?_⟩
  intro K _ _ _ y
  rw [Character.value_tensor,Character.value_dual,Character.value_constant _ _ _ _ _
    (card_const (y.comp C)),hχ,hχ,degree_eval,pow_one,mul_pow]
  rw [mul_mul_mul_comm (a ^ _) _ (χ.value y),mul_inv_cancel,mul_one]

theorem specialize [T2Space B] (hv : WeilLine v) (hw : WeilLine w)
    (H : k[X]) (z : k) (hz : H.eval z ≠ 0)
    (he : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      y H ≠ 0 → v K y = w K y) :
    ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K), v K y = w K y := by
  have hH : H ≠ 0 := by rintro rfl; simp at hz
  have hz' := he k (evalRingHom z) hz
  obtain ⟨χ,hχ⟩ := hv.normalize z
  obtain ⟨ψ,hψ⟩ := hw.normalize z
  have eq : χ = ψ := by
    apply Subtype.ext
    apply detect H hH _ _ _ χ.property ψ.property
    intro K _ _ y _ hy p
    letI : CharP K 3 := charP_of_injective_ringHom (f := y.comp C) (y.comp C).injective 3
    have heq := he K y hy
    rw [hχ,hψ,hz',mul_right_inj,Character.value_eq _ _ p,Character.value_eq ψ _ p] at heq
    exact heq
  intro K _ _ _ y
  rw [hχ,hψ,hz',eq]

end WeilLine
end
end GL3LLC.AffineEtale
