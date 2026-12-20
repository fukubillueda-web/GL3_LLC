import GL3LLC.WittPolar

/-!
# Integral Laurent series estimates for the ghost-residue calculation

All estimates are over a commutative ring. In particular they apply
before reducing an integral lift modulo any power of three.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.WittLift

noncomputable section

variable {R : Type} [CommRing R] {j l : ℤ} {x y : R⸨X⸩}

def From (j : ℤ) (x : R⸨X⸩) : Prop := ∀ i : ℤ, i < j → x.coeff i = 0

theorem from_iff : From j x ↔ (j : WithTop ℤ) ≤ x.orderTop := by
  rw [le_orderTop_iff_forall]
  simp only [From, WithTop.coe_lt_coe]

theorem From.mul (hx : From j x) (hy : From l y) : From (j+l) (x*y) := by
  rw [from_iff,WithTop.coe_add]
  exact (add_le_add (from_iff.mp hx) (from_iff.mp hy)).trans orderTop_add_le_mul

theorem From.pow (hx : From j x) (m : ℕ) : From (m*j) (x^m) := by
  rw [from_iff, ← nsmul_eq_mul, WithTop.coe_nsmul]
  exact (nsmul_le_nsmul_right (from_iff.mp hx) m).trans orderTop_nsmul_le_orderTop_pow

theorem From.mono (hx : From j x) (h : l ≤ j) : From l x :=
  fun i hi => hx i (hi.trans_le h)

theorem From.add (hx : From j x) (hy : From j y) : From j (x+y) := by
  intro i hi
  rw [coeff_add,hx i hi,hy i hi,add_zero]

theorem From.sum {ι : Type} {s : Finset ι} (f : ι → R⸨X⸩)
    (h : ∀ i ∈ s, From j (f i)) : From j (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [From]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem from_order (x : R⸨X⸩) : From x.order x :=
  fun _ h => coeff_eq_zero_of_lt_order h

theorem from_natCast (a : ℕ) : From 0 (a : R⸨X⸩) := by
  intro i hi
  rw [← single_zero_natCast]
  simp [hi.ne]

theorem from_constant (z : R) : From 0 (HahnSeries.C z : R⸨X⸩) := by
  intro i hi
  simp [C_apply,hi.ne]

/-- Over the ring of Witt lifts the coefficient at index −1 of the
logarithmic error is zero under the strict inequality 3r > N. -/
theorem residue_exp2 (δ : Derivation R R⸨X⸩ R⸨X⸩)
    (hδ : ∀ z, (δ z).coeff (-1) = 0)
    (N r : ℤ) (hr : N < 3*r)
    (G X H Y : R⸨X⸩) (hG : From (-N) G) (hX : From r X)
    (hd : From (r-1) (δ X)) (hH : 2*H=1) (hH0 : From 0 H)
    (hY : (1+X+H*X^2)*Y=1) (hY0 : From 0 Y) :
    (G * δ (1+X+H*X^2) * Y).coeff (-1) = (-(X*δ G)).coeff (-1) := by
  have hdz : δ H = 0 := by
    have he := congrArg δ hH
    rw [show δ 1 = 0 by simp,δ.leibniz,smul_eq_mul,smul_eq_mul,show δ 2 = 0 by
      simpa using δ.map_natCast 2,mul_zero,add_zero] at he
    calc
      _ = H * (2 * δ H) := by rw [← mul_assoc, mul_comm H, hH, one_mul]
      _ = 0 := by rw [he, mul_zero]
  have he : δ (1+X+H*X^2) = (1+X) * δ X := by
    rw [map_add,map_add,show δ 1 = 0 by simp,zero_add,δ.leibniz,hdz,smul_zero,add_zero,
      pow_two,δ.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination X * δ X * hH
  have herr : From (-N + 0 + 2*r + (r-1) + 0) (G*H*X^2*δ X*Y) := by
    simpa only [Nat.cast_ofNat] using (((hG.mul hH0).mul (hX.pow 2)).mul hd).mul hY0
  have hzero := herr (-1) (by omega)
  have ha : G * δ (1+X+H*X^2) * Y + G*H*X^2*δ X*Y = G*δ X := by
    rw [he]
    linear_combination G * δ X * hY
  have hb := hδ (G*X)
  rw [δ.leibniz,smul_eq_mul,smul_eq_mul,coeff_add] at hb
  have hc := congrArg (fun z : R⸨X⸩ => z.coeff (-1)) ha
  simp only [coeff_add,hzero,add_zero] at hc
  rw [hc,coeff_neg]
  exact eq_neg_of_add_eq_zero_left hb

/-- An explicit ghost polynomial on n+1 integral Laurent coordinates. -/
def ghost {n : ℕ} (a : Fin (n+1) → R⸨X⸩) : R⸨X⸩ :=
  ∑ i, (3:R⸨X⸩)^i.val * (a i)^(3^(n-i.val))

theorem ghost_from {n : ℕ} (a : Fin (n+1) → R⸨X⸩) (N : ℤ)
    (ha : ∀ i, -N ≤ (3:ℤ)^(n-i.val) * (a i).order) : From (-N) (ghost a) := by
  apply From.sum
  intro i _
  have hh : From 0 ((3:R⸨X⸩)^i.val) := by simpa using (from_natCast (R := R) 3).pow i.val
  exact (hh.mul ((from_order (a i)).pow _)).mono (by simpa using ha i)

theorem ghost_deriv (δ : Derivation R R⸨X⸩ R⸨X⸩) {n : ℕ} (a : Fin (n+1) → R⸨X⸩) :
    δ (ghost a) =
      (3:R⸨X⸩)^n * ∑ i, a i ^ (3^(n-i.val)-1) * δ (a i) := by
  rw [ghost,map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  rw [δ.leibniz, show δ ((3:R⸨X⸩)^i.val) = 0 by
    simpa using δ.map_natCast (3^i.val),smul_zero,add_zero,δ.leibniz_pow,smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul R⸨X⸩,smul_eq_mul,smul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_assoc,← pow_add,Nat.add_sub_of_le hi]

end
end GL3LLC.WittLift
