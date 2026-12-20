import GL3LLC.AffineFiniteImage
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Detection of a reduced Artin–Schreier phase on a principal open

Use the integer representative of a cyclically shifted exponent. A
single nonzero unshifted coefficient suffices to detect the polynomial.
-/
open Polynomial
open scoped BigOperators

namespace GL3LLC.LocalTrace

def rotate (p N i j : ℕ) : ℕ :=
  j % (p ^ (N-i)) * p^i + j / (p ^ (N-i))

variable {p N i j D : ℕ}

theorem small (hp : 1 < p) (hi : i ≤ N-D) (hd : D ≤ N) (hj : j < p^D) :
    rotate p N i j = j * p^i := by
  have h := hj.trans_le (Nat.pow_le_pow_right (by omega : 0 < p) (show D ≤ N-i by omega))
  rw [rotate,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,add_zero]

theorem bound (hp : 1 < p) (hi : i < N) (hd : D ≤ N) (hj : j < p^D) :
    rotate p N i j + p^(N-D) ≤ p^N := by
  have hp' : 0 < p := by omega
  have hpow : p^D * p^(N-D) = p^N := by rw [← pow_add,Nat.add_sub_of_le hd]
  by_cases h : i ≤ N-D
  · rw [small hp h hd hj, ← hpow]
    calc
      _ ≤ j * p^(N-D) + p^(N-D) := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left j (Nat.pow_le_pow_right hp' h)) _
      _ = (j+1) * p^(N-D) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  have hj' : j / p^(N-i) < p^(D-(N-i)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < p^(N-i)), ← pow_add,
      Nat.sub_add_cancel (by omega : N-i ≤ D)]
    exact hj
  have hr := Nat.mod_lt j (by positivity : 0 < p^(N-i))
  have hmul := Nat.mul_le_mul_right (p^i) hr
  rw [Nat.succ_mul, ← pow_add, Nat.sub_add_cancel hi.le] at hmul
  have hfac : p^(D-(N-i)) * p^(N-D) = p^i := by
    rw [← pow_add, show D-(N-i)+(N-D)=i by omega]
  have hprod : p^(D-(N-i)) + p^(N-D) ≤ p^i + 1 := by
    have hx : 0 < p^(D-(N-i)) := by positivity
    have hy : 0 < p^(N-D) := by positivity
    nlinarith [Nat.mul_le_mul (show 1 ≤ p^(D-(N-i)) from hx) (show 1 ≤ p^(N-D) from hy)]
  unfold rotate
  omega

theorem separate (hp : 1 < p) (hi : i < N) (hd : 2*D < N) (hj : j < p^D)
    (hj' : j = 0 ∨ ¬ p ∣ j) {t : ℕ} (ht : t < p^D) (ht' : ¬ p ∣ t)
    (he : t = rotate p N i j) : i = 0 ∧ j = t := by
  by_cases h : i ≤ N-D
  · rw [small hp h (by omega) hj] at he
    rcases i with _|i
    · simpa using he.symm
    · exact (ht' (he.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero i)) j)).elim
  rcases hj' with rfl|hj'
  · simp [rotate] at he
    exact (ht' (by rw [he]; exact dvd_zero p)).elim
  have hr : 0 < j % p^(N-i) := Nat.pos_of_ne_zero fun e =>
    hj' ((dvd_pow_self p (by omega : N-i ≠ 0)).trans (Nat.dvd_of_mod_eq_zero e))
  have hle := Nat.pow_le_pow_right (by omega : 0 < p) (show D ≤ i by omega)
  have hh : p^i ≤ j % p^(N-i) * p^i := by simpa using Nat.mul_le_mul_right (p^i) hr
  apply False.elim
  apply (not_le_of_gt ht)
  rw [he]
  exact hle.trans (hh.trans (Nat.le_add_right _ _))

theorem rotated_power {K : Type} [Field K] [Finite K] (x : K) (hc : Nat.card K = p^N)
    (hi : i < N) (j : ℕ) :
    x^(rotate p N i j) = (x^j)^(p^i) := by
  letI := Fintype.ofFinite K
  have h : x^(p^N) = x := by rw [← hc,Nat.card_eq_fintype_card,FiniteField.pow_card]
  rw [← pow_mul, show j * p^i = j % p^(N-i) * p^i + p^N * (j / p^(N-i)) by
    have hp : p^(N-i) * p^i = p^N := by rw [← pow_add, Nat.sub_add_cancel hi.le]
    calc
      j * p^i = (j % p^(N-i) + p^(N-i)*(j/p^(N-i))) * p^i :=
        congrArg (· * p^i) (Nat.mod_add_div _ _).symm
      _ = _ := by rw [← hp]; ring,
    rotate, pow_add, pow_add, pow_mul x (p^N), h]

variable {k K : Type} [Field k] [Field K] [Finite K]

noncomputable def expansion (p N : ℕ) (f : k[X]) (ι : k →+* K) : K[X] :=
  ∑ i ∈ Finset.range N, ∑ j ∈ f.support,
    C (ι (f.coeff j) ^ (p^i)) * X ^ (rotate p N i j)

theorem expansion_eval [CharP K p] [Fact p.Prime] (hc : Nat.card K = p^N)
    (f : k[X]) (ι : k →+* K) (x : K) :
    (expansion p N f ι).eval x =
      ∑ i ∈ Finset.range N, (eval₂ ι x f) ^ (p^i) := by
  rw [expansion,eval_finsetSum,eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_finsetSum,sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,eval_pow,eval_X,rotated_power x hc (Finset.mem_range.mp hi),mul_pow]

omit [Finite K] in
theorem expansion_degree (hp : 1 < p) (hd : 2*D < N) (f : k[X])
    (hj : f.natDegree < p^D) (ι : k →+* K) :
    (expansion p N f ι).natDegree ≤ p^N - p^(N-D) := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj'
  apply (natDegree_C_mul_X_pow_le _ _).trans
  have h := bound hp (Finset.mem_range.mp hi) (by omega : D ≤ N)
    ((le_natDegree_of_mem_supp j hj').trans_lt hj)
  omega

def Reduced (p : ℕ) (f : k[X]) : Prop :=
  ∀ j ∈ f.support, j = 0 ∨ ¬ p ∣ j

omit [Finite K] in
theorem expansion_nonzero (hp : 1 < p) (hd : 2*D < N) {f : k[X]}
    (hj : f.natDegree < p^D) (hr : Reduced p f) (hpos : f.natDegree ≠ 0)
    (ι : k →+* K) : expansion p N f ι ≠ 0 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hpos
  have ht := natDegree_mem_support_of_nonzero hf
  have hn := (hr _ ht).resolve_left hpos
  have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hsep (i : ℕ) (hi : i ∈ Finset.range N) (j : ℕ) (hj' : j ∈ f.support)
      (he : f.natDegree = rotate p N i j) : i = 0 ∧ j = f.natDegree :=
    separate hp (Finset.mem_range.mp hi) hd
      ((le_natDegree_of_mem_supp j hj').trans_lt hj) (hr j hj') hj hn he
  intro hz
  have he := congrArg (fun g : K[X] => g.coeff f.natDegree) hz
  simp only [expansion,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at he
  rw [Finset.sum_eq_single_of_mem 0 h0] at he
  · rw [Finset.sum_eq_single_of_mem _ ht] at he
    · rw [small hp (by omega : 0 ≤ N-D) (by omega) hj,pow_zero,mul_one,if_pos rfl,
        pow_one,coeff_natDegree] at he
      exact ((map_ne_zero ι).mpr (leadingCoeff_ne_zero.mpr hf)) he
    · intro j hj' hne
      exact if_neg fun h => hne (hsep 0 h0 j hj' h).2
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj'
    exact if_neg fun h => hne (hsep i hi j hj' h).1

theorem trace_detects [CharP K p] [Fact p.Prime] (hp : 1 < p)
    (hc : Nat.card K = p^N) (hd : 2*D < N) (f H : k[X]) (ι : k →+* K)
    (hj : f.natDegree < p^D) (hr : Reduced p f)
    (hH : H ≠ 0) (hB : H.natDegree < p^(N-D))
    (hv : ∀ x : K, eval₂ ι x H ≠ 0 →
      ∑ i ∈ Finset.range N, (eval₂ ι x f) ^ (p^i) = 0) :
    f.natDegree = 0 := by
  letI := Fintype.ofFinite K
  by_contra hpos
  apply mul_ne_zero (expansion_nonzero hp hd hj hr hpos ι) (Polynomial.map_ne_zero (f := ι) hH)
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id)
  · intro x
    rw [id_eq,eval_mul,expansion_eval hc,eval_map]
    by_cases h : eval₂ ι x H = 0
    · rw [h,mul_zero]
    rw [hv _ h,zero_mul]
  · rw [← Nat.card_eq_fintype_card,hc]
    apply lt_of_le_of_lt natDegree_mul_le
    have hdeg := expansion_degree hp hd f hj ι
    have hm : (H.map ι).natDegree ≤ H.natDegree := natDegree_map_le
    have hh := Nat.pow_le_pow_right (by omega : 0 < p) (Nat.sub_le N D)
    omega

end GL3LLC.LocalTrace
