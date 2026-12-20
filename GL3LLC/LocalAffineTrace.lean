import GL3LLC.LocalTracePolynomial
open Polynomial

namespace GL3LLC.AffineEtale.Local

open LocalTrace

noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite k] [Finite K]

/-- Finite fields of every positive relative degree. -/
theorem extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : k →+* K), Nat.card K = Nat.card k ^ n := by
  let p := ringChar k
  letI : Fact (Nat.Prime p) := ⟨CharP.char_is_prime k p⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let d := Module.finrank (ZMod p) k
  have hd : 0 < d := Module.finrank_pos
  have h : d*n ≠ 0 := (Nat.mul_pos hd hn).ne'
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := k)
    (L := GaloisField p (d*n)) (by rw [GaloisField.finrank p h]; exact dvd_mul_right d n)
  refine ⟨GaloisField p (d*n),inferInstance,inferInstance,ι.toRingHom,?_⟩
  rw [GaloisField.card p _ h, ← FiniteField.pow_finrank_eq_natCard p k, pow_mul]

theorem open_point (H : k[X]) (hH : H ≠ 0) (n : ℕ) (hn : H.natDegree < n) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (y : k[X] →+* K),
      Nat.card K = Nat.card k ^ n ∧ y H ≠ 0 := by
  obtain ⟨L,f,h,ι,hc⟩ := extension k n (by omega)
  letI := Fintype.ofFinite L
  have hm : (H.map ι).natDegree < Fintype.card L := by
    rw [← Nat.card_eq_fintype_card,hc]
    exact natDegree_map_le.trans_lt (hn.trans (Nat.lt_pow_self Finite.one_lt_card))
  by_contra he
  apply Polynomial.map_ne_zero (f := ι) hH
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id _ hm
  intro x
  rw [id_eq,eval_map]
  exact by_contra fun h' => he ⟨L,f,h,eval₂RingHom ι x,hc,h'⟩

variable {x : Point k[X]} {A : Type*} [CommGroup A] [TopologicalSpace A]

def Constant (α : Character x A) : Prop :=
  ∃ a : A, (a = 1 → α.val = 1) ∧
    ∀ (L : Type) [Field L] [Finite L] (y : k[X] →+* L) (n : ℕ),
      Nat.card L = Nat.card k ^ n → α.value y = a ^ n

def Vanishes (H : k[X]) (α : Character x A) : Prop :=
  ∀ (L : Type) [Field L] [Finite L] (y : k[X] →+* L), y H ≠ 0 → α.value y = 1

theorem constant_detect {H : k[X]} (hH : H ≠ 0) {α : Character x A}
    (hc : Constant α) (hv : Vanishes H α) : α.val = 1 := by
  obtain ⟨a,ha,he⟩ := hc
  have hh (n : ℕ) (hn : H.natDegree < n) : a ^ n = 1 := by
    obtain ⟨L,_,_,y,hd,hy⟩ := open_point H hH n hn
    exact (he L y n hd).symm.trans (hv L y hy)
  have h := hh (H.natDegree+1+1) (by omega)
  rw [pow_succ,hh _ (by omega),one_mul] at h
  exact ha h

/-- The geometric Kummer sequence over the algebraic closure,
using Pic(A¹) = 0 and constant units. -/
axiom kummer [DiscreteTopology A] {r : ℕ} (hr : r.Prime) (ha : Nat.card A = r)
    (hne : r ≠ ringChar k) (α : Character x A) : Constant α

/-- Artin–Schreier theory on the affine line. Vanishing of affine
H¹(O) gives polynomial representatives. The trace criterion is
the splitting criterion for z^p-z=f at a finite point. -/
axiom artinSchreier [DiscreteTopology A] (ha : Nat.card A = ringChar k)
    (α : Character x A) :
    ∃ f : k[X], (∀ g : k[X], (f - (g^(ringChar k) - g)).natDegree = 0 → Constant α) ∧
      ∀ (L : Type) [Field L] [Finite L] (y : k[X] →+* L) (N : ℕ),
        Nat.card L = (ringChar k)^N → α.value y = 1 →
          ∑ i ∈ Finset.range N, (y f)^((ringChar k)^i) = 0

theorem reduce {p : ℕ} [Fact p.Prime] [CharP k p] (f : k[X]) :
    ∃ g : k[X], Reduced p (f - (g^p - g)) := by
  induction f using Polynomial.induction_on' with
  | add f g h k =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := k
    refine ⟨u+v, ?_⟩
    rw [add_pow_char, show f+g-(u^p+v^p-(u+v)) = (f-(u^p-u))+(g-(v^p-v)) by ring]
    intro j hj
    exact (Finset.mem_union.mp (support_add hj)).elim (hu j) (hv j)
  | monomial n a =>
    induction n using Nat.strong_induction_on generalizing a with
    | h n ih =>
      by_cases he : n = 0 ∨ ¬p ∣ n
      · refine ⟨0,?_⟩
        rw [zero_pow (Fact.out : p.Prime).ne_zero,sub_zero,sub_zero]
        intro j hj
        exact (Finset.mem_singleton.mp (support_monomial_subset _ _ hj)).symm ▸ he
      push Not at he
      obtain ⟨b,hb⟩ := Finite.surjective_of_injective (frobenius_inj k p) a
      change b^p = a at hb
      obtain ⟨g,hg⟩ := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero he.1)
        (Fact.out : p.Prime).one_lt) b
      let t := monomial (n/p) b
      have hpow : t^p = monomial n a := by
        unfold t
        rw [← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow,hb,← pow_mul,
          Nat.div_mul_cancel he.2,C_mul_X_pow_eq_monomial]
      refine ⟨t+g,?_⟩
      rw [add_pow_char,hpow,show monomial n a-(monomial n a+g^p-(t+g)) = t-(g^p-g) by ring]
      exact hg

theorem trace_reduction {p N : ℕ} [Fact p.Prime] [CharP K p] (hc : Nat.card K = p^N)
    (z w : K) :
    ∑ i ∈ Finset.range N, (z - (w^p - w))^(p^i) = ∑ i ∈ Finset.range N, z^(p^i) := by
  letI := Fintype.ofFinite K
  have he (i : ℕ) : (z - (w^p-w))^(p^i) =
      z^(p^i) - (w^(p^(i+1)) - w^(p^i)) := by
    rw [sub_pow_char_pow,sub_pow_char_pow,← pow_mul,pow_succ']
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => w^(p^i)), ← hc,
    Nat.card_eq_fintype_card,FiniteField.pow_card,pow_zero,pow_one,sub_self,sub_zero]

theorem prime_detect [DiscreteTopology A] {r : ℕ} (hr : r.Prime) (ha : Nat.card A = r)
    {H : k[X]} (hH : H ≠ 0) {α : Character x A} (hv : Vanishes H α) : α.val = 1 := by
  apply constant_detect hH _ hv
  by_cases hc : r = ringChar k
  · rw [hc] at ha hr
    let p := ringChar k
    letI : Fact p.Prime := ⟨hr⟩
    obtain ⟨f,hf,ht⟩ := artinSchreier ha α
    obtain ⟨g,hg⟩ := reduce (p := p) f
    apply hf g
    let u := f - (g^p - g)
    let D := u.natDegree + 1
    let n := 2*D + H.natDegree + 1
    obtain ⟨L,inst,hfin,ι,hL⟩ := extension k n (by unfold n; omega)
    letI : CharP L p := CharP.of_ringHom_of_ne_zero ι p hr.ne_zero
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    let d := Module.finrank (ZMod p) k
    have hd : 0 < d := Module.finrank_pos
    have hN : Nat.card L = p^(d*n) := by
      rw [pow_mul,FiniteField.pow_finrank_eq_natCard p k,hL]
    have hle := Nat.le_mul_of_pos_left n hd
    have hl : 2*D < d*n := by unfold n at *; omega
    have hj : u.natDegree < p^D :=
      (Nat.lt_succ_self _).trans (Nat.lt_pow_self hr.one_lt)
    have hB : H.natDegree < p^(d*n-D) := by
      apply lt_trans _ (Nat.lt_pow_self hr.one_lt)
      unfold n at hle ⊢
      omega
    apply trace_detects hr.one_lt hN hl u H ι hj hg hH hB
    intro z hz
    let y := eval₂RingHom ι z
    change ∑ i ∈ Finset.range (d*n), (y (f - (g^p - g)))^(p^i) = 0
    simp only [map_sub,map_pow]
    rw [trace_reduction hN]
    exact ht L y (d*n) hN (hv L y hz)
  exact kummer hr ha hc α

omit [Finite k] in
theorem from_closed {H : k[X]} {α : Character x A}
    (hv : ∀ (L : Type) [Field L] [Finite L] (y : k[X] →+* L), Function.Surjective y →
      y H ≠ 0 → α.value y = 1) : Vanishes H α := by
  intro L _ _ y hy
  classical
  letI := Fintype.ofFinite y.range
  letI : Field y.range := Fintype.fieldOfDomain _
  letI : Algebra y.range L := y.range.subtype.toAlgebra
  let d := Module.finrank y.range L
  have hq : Nat.card L = Nat.card y.range ^ d := Module.natCard_eq_pow_finrank (K := y.range) (V := L)
  have hn : y.rangeRestrict H ≠ 0 := fun h => hy (congrArg Subtype.val h)
  change α.value (y.range.subtype.comp y.rangeRestrict) = 1
  rw [Character.value_extend _ _ _ d hq,hv _ _ y.rangeRestrict_surjective hn,one_pow]

end
end GL3LLC.AffineEtale.Local
