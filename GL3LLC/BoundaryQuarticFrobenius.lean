import GL3LLC.BoundaryConstruction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# The boundary quartic without a rational root

Four distinct roots are permuted without fixed points by Frobenius.
For two pairs of opposite roots the product of their differences has
square `d²`, so it lies in the base field. A cycle of length four would
negate this product. The two remaining orbits therefore each descend
to a monic irreducible quadratic.
-/

open Polynomial

namespace GL3LLC.BoundaryQuarticFrobenius

open BoundaryConstruction

noncomputable section

variable {k : Type*} [Field k] (c d : k)

theorem monic : (boundaryQuartic c d).Monic := by
  unfold boundaryQuartic
  rw [sub_eq_add_neg, add_assoc]
  apply monic_X_pow_add
  compute_degree!

theorem degree_four : (boundaryQuartic c d).natDegree = 4 := by
  unfold boundaryQuartic
  compute_degree!

variable [CharP k 3] (hd : d ≠ 0)

include hd in
theorem separable : (boundaryQuartic c d).Separable := by
  rw [separable_def', boundaryQuartic_derivative_char_three]
  refine ⟨C ((d^2)⁻¹), -C ((d^2)⁻¹) * (X - C c), ?_⟩
  calc
    _ = C ((d^2)⁻¹) * C (d^2) := by unfold boundaryQuartic; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ (pow_ne_zero 2 hd), C_1]

local notation "K" => AlgebraicClosure k
local notation "ι" => algebraMap k (AlgebraicClosure k)
local notation "R" => Polynomial.rootSet (boundaryQuartic c d) (AlgebraicClosure k)

include hd in
theorem four_roots : Fintype.card R = 4 := by
  rw [card_rootSet_eq_natDegree (separable c d hd) (IsAlgClosed.splits _), degree_four]

include hd in
private theorem root_finset :
    ∃ s : Finset K, s.card = 4 ∧ (∀ x, x ∈ s ↔ x ∈ R) ∧
      (boundaryQuartic c d).map ι = ∏ x ∈ s, (X - C x) := by
  classical
  let P := (boundaryQuartic c d).map ι
  have hsplit := IsAlgClosed.splits P
  have hnd : P.roots.Nodup := nodup_roots (separable c d hd).map
  refine ⟨P.roots.toFinset, ?_, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup hnd, ← hsplit.natDegree_eq_card_roots,
      natDegree_map, degree_four]
  · intro x
    rw [Multiset.mem_toFinset]
    exact mem_aroots.trans mem_rootSet.symm
  · change P = (Multiset.map (fun x => X - C x) P.roots.toFinset.val).prod
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    exact hsplit.eq_prod_roots_of_monic ((monic c d).map _)

omit [CharP k 3] in
private theorem mem_iff (x : K) : x ∈ R ↔ x^4 - ι c * x^3 + (ι d)^2 = 0 := by
  rw [mem_rootSet_of_ne (monic c d).ne_zero]
  simp [boundaryQuartic]

private theorem pair_identity (x y : K) (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) :
    (ι d)^2 * (x-y)^2 = (x*y)^3 := by
  letI : CharP K 3 := charP_of_injective_algebraMap' k 3
  rw [mem_iff] at hx hy
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  rw [mul_left_comm, ← pow_succ', show 2+1 = (3:ℕ) by rfl, sub_pow_char (p := 3)]
  linear_combination x^3 * hy - y^3 * hx

variable [Fintype k]
local notation "σ" => FiniteField.frobeniusAlgHom k (AlgebraicClosure k)

omit [CharP k 3] in
private theorem fixed (x : K) (hx : σ x = x) : ∃ a : k, ι a = x := by
  let f : k[X] := X ^ Fintype.card k - X
  have hs : f.Splits := by
    rw [splits_iff_card_roots]
    unfold f
    rw [FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]
    simp
  have hr : x ∈ (f.map ι).roots := by
    rw [mem_roots_map (FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card)]
    simpa using sub_eq_zero.mpr (show x ^ Fintype.card k = x from hx)
  rw [hs.roots_map] at hr
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hr
  exact ⟨a, ha⟩

omit [CharP k 3] in
private theorem frob_mem (x : K) (hx : x ∈ R) : σ x ∈ R := by
  rw [mem_rootSet_of_ne (monic c d).ne_zero] at hx ⊢
  rw [aeval_algHom_apply, hx, map_zero]

variable (hno : ∀ t : k, t^4 - c*t^3 + d^2 ≠ 0)

omit [CharP k 3] in
include hno in
private theorem not_fixed (x : K) (hx : x ∈ R) : σ x ≠ x := by
  intro he
  obtain ⟨a, rfl⟩ := fixed _ he
  apply hno a
  apply (algebraMap k K).injective
  rw [map_add, map_sub, map_mul, map_pow, map_pow, map_pow, map_zero]
  exact (mem_iff _ _ _).mp hx

omit [Fintype k] in
include hd in
private theorem four_factor (x y z w : K)
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    (boundaryQuartic c d).map ι = (X - C x) * (X - C y) * ((X - C z) * (X - C w)) ∧
    ∀ v ∈ R, v = x ∨ v = y ∨ v = z ∨ v = w := by
  classical
  obtain ⟨s, hs, hmem, hprod⟩ := root_finset c d hd
  have he : ({x,y,z,w} : Finset K) = s := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hmem, hx, hy, hz, hw]
    · simp [hs, hxy, hxz, hxw, hyz, hyw, hzw]
  subst s
  constructor
  · rw [hprod]
    simp [hxy, hxz, hxw, hyz, hyw, hzw, mul_assoc]
  · intro v hv
    simpa using (hmem v).mpr hv

include hd in
/-- The product of the two opposite differences is a square root of
`d²` and is therefore fixed by Frobenius. -/
private theorem opposite_differences (x y z w : K)
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R)
    (hxz : x ≠ z) (hyw : y ≠ w) (hprod : (x*z)*(y*w) = (ι d)^2) :
    σ ((x-z)*(y-w)) = (x-z)*(y-w) := by
  have he : ((x-z)*(y-w))^2 = (ι d)^2 := by
    have hd' := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hd
    apply mul_left_cancel₀ (pow_ne_zero 4 hd')
    calc
      _ = ((ι d)^2 * (x-z)^2) * ((ι d)^2 * (y-w)^2) := by ring
      _ = (x*z)^3 * (y*w)^3 := by
        rw [pair_identity c d x z hx hz hxz, pair_identity c d y w hy hw hyw]
      _ = _ := by rw [← mul_pow, hprod]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · rw [he, AlgHom.commutes]
  · rw [he, map_neg, AlgHom.commutes]

include hd hno in
private theorem frob_twice (x : K) (hx : x ∈ R) : σ (σ x) = x := by
  classical
  let y := σ x
  let z := σ y
  have hy : y ∈ R := frob_mem c d x hx
  have hz : z ∈ R := frob_mem c d y hy
  have hxy : x ≠ y := (not_fixed c d hno x hx).symm
  have hyz : y ≠ z := (not_fixed c d hno y hy).symm
  change z = x
  by_contra hzx
  change z ≠ x at hzx
  obtain ⟨s, hs, hmem, _⟩ := root_finset c d hd
  obtain ⟨w, hw, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,y,z} : Finset K).card < s.card from Finset.card_le_three.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
  obtain ⟨hwx,hwy,hwz⟩ : w ≠ x ∧ w ≠ y ∧ w ≠ z := hout
  rw [hmem] at hw
  obtain ⟨hp, hall⟩ := four_factor c d hd x y z w hx hy hz hw hxy hzx.symm hwx.symm hyz
    hwy.symm hwz.symm
  have hprod : (x*z)*(y*w) = (ι d)^2 := by
    have h := congrArg (eval 0) hp
    simp [boundaryQuartic] at h
    linear_combination -h
  have hwx' : σ w = x := by
    rcases hall _ (frob_mem c d w hw) with h | h | h | h
    · exact h
    · exact (hwx ((σ).injective h)).elim
    · exact (hwy ((σ).injective h)).elim
    · exact (not_fixed c d hno w hw h).elim
  have hzw : σ z = w := by
    rcases hall _ (frob_mem c d z hz) with h | h | h | h
    · exact (hwz ((σ).injective (hwx'.trans h.symm))).elim
    · exact (hzx ((σ).injective h)).elim
    · exact (not_fixed c d hno z hz h).elim
    · exact h
  have he := opposite_differences c d hd x y z w hx hy hz hw hzx.symm hwy.symm hprod
  rw [map_mul, map_sub, map_sub, hwx', hzw, show σ x = y from rfl,
    show σ y = z from rfl] at he
  letI : CharP K 3 := charP_of_injective_algebraMap' k 3
  have ht : (2:K) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq K 3]; decide)
  apply mul_ne_zero ht (mul_ne_zero (sub_ne_zero.mpr hzx.symm) (sub_ne_zero.mpr hwy.symm))
  linear_combination -he

include hd hno in
/-- Without a base-field root, every geometric root has orbit length two. -/
theorem frobenius_pair (x : K) (hx : x ∈ R) :
    x ^ Fintype.card k ≠ x ∧ x ^ (Fintype.card k ^ 2) = x := by
  rw [pow_two (Fintype.card k), pow_mul]
  exact ⟨not_fixed c d hno x hx, frob_twice c d hd hno x hx⟩

include hd hno in
private theorem pair_polynomial (x : K) (hx : x ∈ R) :
    ∃ p : k[X], p.Monic ∧ p.natDegree = 2 ∧
      p.map ι = (X - C x) * (X - C (σ x)) := by
  have hs := frob_twice c d hd hno x hx
  obtain ⟨a, ha⟩ := fixed (k := k) (x + σ x) (by rw [map_add, hs, add_comm])
  obtain ⟨b, hb⟩ := fixed (k := k) (x * σ x) (by rw [map_mul, hs, mul_comm])
  refine ⟨X^2 - C a * X + C b, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg, add_assoc]
    apply monic_X_pow_add
    compute_degree!
  · compute_degree!
  · rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, map_C, ha, hb, C_add, C_mul]
    ring

include hd hno in
/-- The no-root case has factorization type 2 + 2 over the base field. -/
theorem factorization :
    ∃ p q : k[X], p.Monic ∧ q.Monic ∧ p.natDegree = 2 ∧ q.natDegree = 2 ∧
      Irreducible p ∧ Irreducible q ∧ p ≠ q ∧ boundaryQuartic c d = p * q := by
  classical
  obtain ⟨s, hs, hmem, _⟩ := root_finset c d hd
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨z,hz,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,σ x} : Finset K).card < s.card from Finset.card_le_two.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
  obtain ⟨hzx,hzy⟩ : z ≠ x ∧ z ≠ σ x := hout
  rw [hmem] at hx hz
  have hxw : x ≠ σ z := by
    intro he
    apply hzy
    rw [he, frob_twice c d hd hno z hz]
  have hyw : σ x ≠ σ z := fun he => hzx ((σ).injective he).symm
  have hprod := (four_factor c d hd x (σ x) z (σ z) hx (frob_mem c d x hx)
    hz (frob_mem c d z hz) (not_fixed c d hno x hx).symm hzx.symm hxw hzy.symm
    hyw (not_fixed c d hno z hz).symm).1
  obtain ⟨p,hpm,hp,hp'⟩ := pair_polynomial c d hd hno x hx
  obtain ⟨q,hqm,hq,hq'⟩ := pair_polynomial c d hd hno z hz
  have he : boundaryQuartic c d = p*q := by
    apply Polynomial.map_injective (algebraMap k K) (algebraMap k K).injective
    rw [Polynomial.map_mul, hp', hq', hprod]
  have hnr (a : k) : p.eval a * q.eval a ≠ 0 := by
    rw [← eval_mul, ← he]
    simpa [boundaryQuartic] using hno a
  refine ⟨p, q, hpm, hqm, hp, hq, ?_, ?_, ?_, he⟩
  · exact irreducible_of_degree_le_three_of_not_isRoot (by rw [hp]; decide)
      (fun a => left_ne_zero_of_mul (hnr a))
  · exact irreducible_of_degree_le_three_of_not_isRoot (by rw [hq]; decide)
      (fun a => right_ne_zero_of_mul (hnr a))
  · intro heq
    have h := congrArg (eval x) (hp'.symm.trans ((congrArg (Polynomial.map ι) heq).trans hq'))
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at h
    exact mul_ne_zero (sub_ne_zero.mpr hzx.symm) (sub_ne_zero.mpr hxw) h.symm

end

end GL3LLC.BoundaryQuarticFrobenius
