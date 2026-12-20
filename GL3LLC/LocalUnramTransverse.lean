import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# The transverse determinant sum in unramified degree three

A finite proof of lem:unramified-transverse-sum. In splitting coordinates
the two off-diagonal parameters are x and y (the second one shifted by
Frobenius). We alternately shrink the x and y balls. On the layer removed
at each step, translation in the other variable changes the determinant by
a fixed nontrivial character on the last unit layer. This replaces the
infinite formal coordinate change and works also in characteristic two.
-/

namespace GL3LLC.LocalUnram

noncomputable section

open Finset

/-- Filtered ring data of O_L / p_L^M, with q the size of the *base*
residue field. Division here is just divisibility of ideals in a DVR. -/
structure Jet (S : Type) [CommRing S] [Fintype S] (q M : ℕ) where
  v : S → ℕ
  vadd : ∀ x y, min (v x) (v y) ≤ v (x+y)
  vneg : ∀ x, v (-x) = v x
  vmul : ∀ x y, min M (v x + v y) ≤ v (x*y)
  zero : ∀ x, M ≤ v x → x = 0
  divide : ∀ x z i, v x + i ≤ v z → ∃ u, x*u = z ∧ i ≤ v u
  card : ∀ i, i ≤ M → (univ.filter fun x => i ≤ v x).card = q ^ (3*(M-i))
  σ : S ≃+* S
  iso : ∀ x, v (σ x) = v x

namespace Jet

variable {S : Type} [CommRing S] [Fintype S] {q M : ℕ} (J : Jet S q M)

def ball (i : ℕ) := univ.filter fun x => i ≤ J.v x

@[simp] theorem mem_ball (i : ℕ) (x : S) : x ∈ J.ball i ↔ i ≤ J.v x := by
  simp [ball]

def tr (x : S) := x + J.σ x + J.σ (J.σ x)
def nm (x : S) := x * J.σ x * J.σ (J.σ x)
def det (x y : S) := 1 - J.tr (x*y) + J.nm x + J.nm y

theorem split_det (x y : S) :
    Matrix.det !![1, x, J.σ (J.σ y); y, 1, J.σ x; J.σ (J.σ x), J.σ y, 1] =
      J.det x y := by
  simp [Matrix.det_fin_three, det, tr, nm]
  ring

theorem det_comm (x y : S) : J.det x y = J.det y x := by
  rw [det, det, mul_comm x y, add_right_comm]

private theorem kill (x y : S) (h : M ≤ J.v x + J.v y) : x*y = 0 :=
  J.zero _ ((min_eq_left h).symm.le.trans (J.vmul x y))

private theorem kill3 (x y z : S) (h : M ≤ J.v x + J.v y + J.v z) : x*y*z = 0 := by
  apply J.kill
  have := J.vmul x y
  omega

private theorem vtr (x : S) : J.v x ≤ J.v (J.tr x) := by
  have h := J.vadd x (J.σ x)
  have h' := J.vadd (x + J.σ x) (J.σ (J.σ x))
  simp only [J.iso] at h h'
  unfold tr
  omega

private theorem vnm (x : S) : min M (3*J.v x) ≤ J.v (J.nm x) := by
  have h := J.vmul x (J.σ x)
  have h' := J.vmul (x * J.σ x) (J.σ (J.σ x))
  simp only [J.iso] at h h'
  unfold nm
  omega

private theorem nm_add (y u : S) (h : M ≤ 2*J.v y + J.v u)
    (h' : M ≤ J.v y + 2*J.v u) (h'' : M ≤ 3*J.v u) :
    J.nm (y+u) = J.nm y := by
  simp only [nm, map_add, add_mul, mul_add]
  rw [J.kill3 y (J.σ y) (J.σ (J.σ u)) (by simp only [J.iso]; omega),
    J.kill3 y (J.σ u) (J.σ (J.σ y)) (by simp only [J.iso]; omega),
    J.kill3 y (J.σ u) (J.σ (J.σ u)) (by simp only [J.iso]; omega),
    J.kill3 u (J.σ y) (J.σ (J.σ y)) (by simp only [J.iso]; omega),
    J.kill3 u (J.σ y) (J.σ (J.σ u)) (by simp only [J.iso]; omega),
    J.kill3 u (J.σ u) (J.σ (J.σ y)) (by simp only [J.iso]; omega),
    J.kill3 u (J.σ u) (J.σ (J.σ u)) (by simp only [J.iso]; omega)]
  simp

/-- Only the bilinear term survives translation at complementary depth. -/
private theorem det_translate (x y u z : S) (hx : 1 ≤ J.v x)
    (hy : J.v x ≤ J.v y) (hu : J.v x ≤ J.v u)
    (hxu : M ≤ J.v x + J.v u + 1) (hz : M ≤ J.v z + 1) (he : x*u = z) :
    J.det x (y+u) = J.det x y * (1 - J.tr z) := by
  have ht := J.vtr z
  have hk : J.tr (x*y) * J.tr z = 0 := by
    apply J.kill
    have := J.vtr (x*y)
    have := J.vmul x y
    omega
  have ha : J.nm x * J.tr z = 0 := by apply J.kill; have := J.vnm x; omega
  have hb : J.nm y * J.tr z = 0 := by apply J.kill; have := J.vnm y; omega
  have hadd : J.tr (x*(y+u)) = J.tr (x*y) + J.tr z := by
    simp only [tr, mul_add, he, map_add]
    ring
  rw [det, det, hadd, J.nm_add y u (by omega) (by omega) (by omega)]
  rw [mul_sub, mul_one, add_mul, add_mul, sub_mul, hk, ha, hb]
  ring

/-- The character may be any multiplicative extension of the inverse base
character. Only values of determinants and of 1 minus traces are used. -/
def Primitive (ν : S →* ℂ) : Prop :=
  ∃ z : S, M ≤ J.v z + 1 ∧ ν (1 - J.tr z) ≠ 1

private theorem row_zero (ν : S →* ℂ) (hν : J.Primitive ν)
    (x : S) (d : ℕ) (hx : 1 ≤ J.v x) (hd : J.v x ≤ d) (hm : J.v x + d < M) :
    ∑ y ∈ J.ball d, ν (J.det x y) = 0 := by
  obtain ⟨z, hz, hn⟩ := hν
  obtain ⟨u, he, hu⟩ := J.divide x z (M-1-J.v x) (by omega)
  have eq : (∑ y ∈ J.ball d, ν (J.det x y)) * ν (1 - J.tr z) =
      ∑ y ∈ J.ball d, ν (J.det x y) := by
    rw [Finset.sum_mul]
    refine sum_bij' (fun y _ => y+u) (fun y _ => y-u) ?_ ?_
      (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) ?_
    · intro y hy
      rw [J.mem_ball] at hy ⊢
      exact le_trans (le_min hy (by omega)) (J.vadd y u)
    · intro y hy
      rw [J.mem_ball] at hy ⊢
      rw [sub_eq_add_neg]
      exact le_trans (le_min hy (by rw [J.vneg]; omega)) (J.vadd y (-u))
    · intro y hy
      rw [J.mem_ball] at hy
      rw [J.det_translate x y u z hx (by omega) (by omega) (by omega) hz he, map_mul]
  by_contra hc
  apply hn
  apply mul_left_cancel₀ hc
  rw [eq, mul_one]

def rect (ν : S →* ℂ) (a d : ℕ) : ℂ :=
  ∑ x ∈ J.ball a, ∑ y ∈ J.ball d, ν (J.det x y)

private theorem shrink (ν : S →* ℂ) (hν : J.Primitive ν)
    (a d : ℕ) (ha : 0 < a) (hd : a ≤ d) (hm : a+d < M) :
    J.rect ν a d = J.rect ν d (a+1) := by
  unfold rect
  rw [Finset.sum_comm (s := J.ball d)]
  simp_rw [show ∀ y x, ν (J.det y x) = ν (J.det x y) from
    fun y x => congrArg ν (J.det_comm y x)]
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [J.mem_ball] at hx ⊢
    omega
  · intro x hx hn
    rw [J.mem_ball] at hx hn
    apply J.row_zero ν hν x d <;> omega

private theorem final_rect (ν : S →* ℂ) (a d : ℕ)
    (ha : 0 < a) (hd : a ≤ d) (hne : d ≤ a + 1) (hm : a+d = M) :
    J.rect ν a d = (q:ℂ)^(3*M) := by
  have hone (x : S) (hx : x ∈ J.ball a) (y : S) (hy : y ∈ J.ball d) :
      ν (J.det x y) = 1 := by
    rw [J.mem_ball] at hx hy
    have hx' := J.zero (J.nm x) (le_trans (by omega) (J.vnm x))
    have hy' := J.zero (J.nm y) (le_trans (by omega) (J.vnm y))
    simp [det, J.kill x y (by omega), tr, hx', hy']
  unfold rect
  calc
    _ = ∑ _x ∈ J.ball a, ∑ _y ∈ J.ball d, (1 : ℂ) :=
      sum_congr rfl fun x hx => sum_congr rfl (hone x hx)
    _ = _ := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      unfold ball
      rw [J.card a (by omega), J.card d (by omega), Nat.cast_pow, Nat.cast_pow, ← pow_add]
      congr 1
      omega

private theorem rectangle (ν : S →* ℂ) (hν : J.Primitive ν)
    (a d : ℕ) (ha : 0 < a) (hd : a ≤ d) (hne : d ≤ a+1) (hm : a+d ≤ M) :
    J.rect ν a d = (q:ℂ)^(3*M) := by
  rcases hm.eq_or_lt with h|h
  · exact J.final_rect ν a d ha hd hne h
  rw [J.shrink ν hν a d ha hd h]
  exact rectangle ν hν d (a+1) (by omega) hne (by omega) (by omega)
termination_by M - (a+d)
decreasing_by omega

/-- The determinant sum on the full transverse complement. -/
theorem transverse_sum (ν : S →* ℂ) (hν : J.Primitive ν)
    (b : ℕ) (hb : 1 ≤ b) (hm : 2*b ≤ M) :
    (∑ x ∈ J.ball b, ∑ y ∈ J.ball b, ν (J.det x y)) = (q:ℂ)^(3*M) :=
  J.rectangle ν hν b b hb le_rfl (by omega) (by omega)

end Jet
end
end GL3LLC.LocalUnram
