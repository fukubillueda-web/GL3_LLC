import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.IntervalCases
import Mathlib.GroupTheory.IndexNormal

/-!
# A fixed element for the tame action on a small group

For a nontrivial automorphism of prime order the fixed subgroup has
smaller cardinality, congruent to that of the group modulo the prime.
Thus the cyclic inertia image has 2-power order. If the whole image has
order divisible by three, an element of order three in the Frobenius
subgroup centralizes inertia. Its fixed subgroup has order three and is
stable under the entire image.
-/

namespace GL3LLC.TameSmallAction

open MulAction Subgroup

variable {X : Type} [CommGroup X] [Finite X] (H : Subgroup (MulAut X))

private def fixed (y : H) : Subgroup X where
  carrier := fixedPoints (zpowers y) X
  one_mem' := fun _ => smul_one _
  mul_mem' := fun hx hy g => by rw [smul_mul', hx g, hy g]
  inv_mem' := fun hx g => by rw [smul_inv', hx g]

private theorem fixed_card (hx : Nat.card X = 3 ∨ Nat.card X = 9)
    (y : H) (p : ℕ) (hp : Nat.Prime p) (hy : orderOf y = p) :
    p = 2 ∨ (p = 3 ∧ Nat.card (fixed H y) = 3) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p (zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  have hd := (fixed H y).card_subgroup_dvd_card
  have hl : Nat.card (fixed H y) < Nat.card X := by
    refine lt_of_le_of_ne (fixed H y).card_le_card_group ?_
    intro he
    have ht := ((fixed H y).card_eq_iff_eq_top).mp he
    have hye : y = 1 := by
      apply Subtype.ext
      apply MulEquiv.ext
      intro x
      have hx' : x ∈ fixed H y := ht.symm ▸ mem_top _
      exact (mem_fixedPoints.mp hx') ⟨y, mem_zpowers y⟩
    rw [hye, orderOf_one] at hy
    exact hp.ne_one hy.symm
  have hm : p ∣ Nat.card X - Nat.card (fixed H y) :=
    (Nat.modEq_iff_dvd' hl.le).mp (hP.card_modEq_card_fixedPoints X).symm
  have hf : Nat.card (fixed H y) = 1 ∨ Nat.card (fixed H y) = 3 := by
    rcases hx with h | h
    · rw [h] at hd
      exact (Nat.dvd_prime Nat.prime_three).mp hd
    · rw [h] at hd
      obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_three (m := 2)).mp hd
      interval_cases i
      · exact Or.inl he
      · exact Or.inr he
      · exact (hl.ne (he.trans h.symm)).elim
  have hk : Nat.card X - Nat.card (fixed H y) = 2 ∨
      Nat.card X - Nat.card (fixed H y) = 8 ∨
      (Nat.card X - Nat.card (fixed H y) = 6 ∧ Nat.card (fixed H y) = 3) := by omega
  rcases hk with he | he | ⟨he, h⟩
  · rw [he] at hm
    exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp hm).resolve_left hp.ne_one)
  · rw [he] at hm
    have h2 := hp.dvd_of_dvd_pow (n := 3) (m := 2) hm
    exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
  · rw [he, show 6 = 2 * 3 by rfl] at hm
    rcases hp.dvd_mul.mp hm with h2 | h3
    · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
    · exact Or.inr ⟨((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one, h⟩

private theorem tame_aut (hx : Nat.card X = 3 ∨ Nat.card X = 9)
    (c : H) (hct : ¬ 3 ∣ orderOf c) : ¬ 3 ∣ Nat.card (MulAut (zpowers c)) := by
  have hpow : ∃ k : ℕ, orderOf c = 2^k := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos c).ne' ?_⟩
    intro p hp hd
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := zpowers c) p
      (by rwa [Nat.card_zpowers])
    rcases fixed_card H hx y.val p hp ((orderOf_coe y).trans hy) with he | ⟨he, _⟩
    · exact he
    · exact (hct (he ▸ hd)).elim
  rw [IsCyclic.card_mulAut, Nat.card_zpowers]
  obtain ⟨k, he⟩ := hpow
  rw [he]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.totient_prime_pow Nat.prime_two (by omega), show 2-1=1 by rfl, mul_one]
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

omit [Finite X] in
private theorem index_dvd (c t : H) (hn : (zpowers c).Normal)
    (hgen : ∀ h : H, ∃ i j : ℤ, h = t^i * c^j) : (zpowers c).index ∣ orderOf t := by
  letI := hn
  let f := QuotientGroup.mk' (zpowers c)
  have ht : zpowers (f t) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (zpowers c) x
    obtain ⟨i, j, rfl⟩ := hgen u
    have hc : f c = 1 := QuotientGroup.eq_one_iff _ |>.mpr (mem_zpowers c)
    rw [map_mul, map_zpow, map_zpow, hc, one_zpow, mul_one]
    exact zpow_mem (mem_zpowers _) _
  rw [index_eq_card, ← Subgroup.card_top, ← ht, Nat.card_zpowers]
  exact orderOf_map_dvd f t

private theorem central_three (hx : Nat.card X = 3 ∨ Nat.card X = 9)
    (c t : H) (hct : ¬ 3 ∣ orderOf c) (hn : (zpowers c).Normal)
    (hgen : ∀ h : H, ∃ i j : ℤ, h = t^i * c^j) (h3 : 3 ∣ Nat.card H) :
    ∃ y : H, orderOf y = 3 ∧ ∀ h : H, Commute y h := by
  letI := hn
  have hd : 3 ∣ orderOf t := by
    rw [← (zpowers c).index_mul_card, Nat.card_zpowers] at h3
    exact dvd_trans ((Nat.prime_three.dvd_mul.mp h3).resolve_right hct)
      (index_dvd H c t hn hgen)
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := zpowers t) 3
    (by rwa [Nat.card_zpowers])
  let y := w.val
  have hy : orderOf y = 3 := (orderOf_coe w).trans hw
  have ht : Commute y t := by
    obtain ⟨i, he⟩ := mem_zpowers_iff.mp w.property
    unfold y
    rw [← he]
    exact (Commute.refl t).zpow_left i
  have hc : Commute y c := by
    let f : H →* MulAut (zpowers c) := MulAut.conjNormal
    have hf : f y = 1 := by
      apply orderOf_eq_one_iff.mp
      have h₁ := orderOf_map_dvd f y
      rw [hy] at h₁
      rcases (Nat.dvd_prime Nat.prime_three).mp h₁ with he | he
      · exact he
      · exact (tame_aut H hx c hct (he ▸ orderOf_dvd_natCard (f y))).elim
    have hh : y * c * y⁻¹ = c := by
      have h := MulAut.conjNormal_apply y (⟨c, mem_zpowers c⟩ : zpowers c)
      change ↑(f y ⟨c, mem_zpowers c⟩) = y * c * y⁻¹ at h
      rw [hf] at h
      exact h.symm
    exact mul_inv_eq_iff_eq_mul.mp hh
  refine ⟨y, hy, fun h => ?_⟩
  obtain ⟨i, j, rfl⟩ := hgen h
  exact (ht.zpow_right i).mul_right (hc.zpow_right j)

private theorem small_orbit (y : H) (hy : ∀ h : H, Commute y h)
    (hf : Nat.card (fixed H y) = 3) :
    ∃ x : X, x ≠ 1 ∧ ((stabilizer H x).index = 1 ∨ (stabilizer H x).index = 2) := by
  haveI : Nontrivial (fixed H y) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne (1 : fixed H y)
  have hx : v.val ≠ 1 := fun h => hv (Subtype.ext h)
  refine ⟨v.val, hx, ?_⟩
  have hs : orbit H v.val ⊆ (fixed H y : Set X) := by
    rintro _ ⟨h, rfl⟩
    change ∀ g : zpowers y, g.val • (h • v.val) = h • v.val
    intro g
    have hgh : Commute g.val h := by
      obtain ⟨j, hj⟩ := mem_zpowers_iff.mp g.property
      rw [← hj]
      exact (hy h).zpow_left j
    have hg : g.val • v.val = v.val := mem_fixedPoints.mp v.property g
    rw [← mul_smul, hgh.eq, mul_smul, hg]
  have hss : orbit H v.val ⊂ (fixed H y : Set X) := by
    refine (Set.ssubset_iff_of_subset hs).mpr ⟨1, (fixed H y).one_mem, ?_⟩
    rintro ⟨h, he⟩
    exact hx ((h.val).injective (he.trans (map_one h.val).symm))
  have hlt := Set.ncard_lt_ncard hss
  rw [← Nat.card_coe_set_eq (fixed H y : Set X)] at hlt
  change (orbit H v.val).ncard < Nat.card (fixed H y) at hlt
  have hpos : 0 < (orbit H v.val).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, mem_orbit_self _⟩
  rw [index_stabilizer]
  omega

/-- A tame cyclic-by-cyclic action on a group of order three or nine
fixes a nonidentity element after passing to a normal subgroup of index
prime to three. -/
theorem exists_fixed (hx : Nat.card X = 3 ∨ Nat.card X = 9)
    (_hc : ∀ x : X, x^3 = 1) (H : Subgroup (MulAut X)) (c t : H)
    (hct : ¬ 3 ∣ orderOf c) (hn : (zpowers c).Normal)
    (hgen : ∀ h : H, ∃ i j : ℤ, h = t^i * c^j) :
    ∃ N : Subgroup H, N.Normal ∧ ¬ 3 ∣ N.index ∧ ∃ x : X, x ≠ 1 ∧ ∀ h ∈ N, h.val x = x := by
  by_cases h3 : 3 ∣ Nat.card H
  · obtain ⟨y, hy, hyc⟩ := central_three H hx c t hct hn hgen h3
    have hf := ((fixed_card H hx y 3 Nat.prime_three hy).resolve_left (by decide)).2
    obtain ⟨x, hx', hi⟩ := small_orbit H y hyc hf
    refine ⟨stabilizer H x, ?_, by omega, x, hx', fun _ h => mem_stabilizer_iff.mp h⟩
    rcases hi with h | h
    · rw [index_eq_one.mp h]
      infer_instance
    · exact normal_of_index_eq_two h
  · haveI : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hx'⟩ := exists_ne (1 : X)
    refine ⟨⊥, inferInstance, by rwa [index_bot], x, hx', ?_⟩
    intro h hh
    rw [Subgroup.mem_bot.mp hh]
    rfl

/-- In this action every subgroup index prime to three is a power of two. -/
theorem index_two_power (hx : Nat.card X = 3 ∨ Nat.card X = 9)
    (N : Subgroup H) (ht : ¬ 3 ∣ N.index) : ∃ k : ℕ, N.index = 2^k := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by intro h; simp [h] at ht) ?_⟩
  intro p hp hd
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := H) p (hd.trans N.index_dvd_card)
  rcases fixed_card H hx y p hp hy with he | ⟨he,_⟩
  · exact he
  · exact (ht (he ▸ hd)).elim

end GL3LLC.TameSmallAction
