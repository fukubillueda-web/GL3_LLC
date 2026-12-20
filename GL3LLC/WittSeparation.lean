import GL3LLC.WittGhost
import GL3LLC.WittCritical

/-!
# Separation of standard Witt representatives on principal units

At a first distinct coordinate, truncate both characters to end at
that coordinate. All earlier entries agree, so the difference is
an ordinary Artin–Schreier character of positive prime-to-three pole
order. This proves injectivity without assumptions about Witt carries.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open Fourier HahnSeries

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

omit [Finite k] [CharP k 3] in
theorem Polar.sub {x y : k⸨X⸩} (hx : Polar x) (hy : Polar y) : Polar (x-y) := by
  intro i hi
  by_cases h : x.coeff i = 0
  · apply hy
    intro he
    exact hi (by rw [coeff_sub,h,he,sub_zero])
  exact hx i h

theorem Polar.eq_zero_of_tame {x : k⸨X⸩} (hx : Polar x)
    (h : QuasiCharTrivialOnUnitFiltration _ (asChar k x) 1) : x = 0 := by
  by_contra hne
  have hn := hx.order_neg hne
  let m := (-x.order).toNat
  have hm : 0 < m := by unfold m; omega
  have ho : ord k⸨X⸩ x = ((-(m:ℤ)) : WithTop ℤ) := by
    rw [ord_laurent hne, show x.order = -(m:ℤ) by unfold m; omega]
    rfl
  have hu := ((canonicalLocalQuasiCharData _ (asChar k x)).trivialOnUnitFiltration_iff 1).mp h
  rw [asChar_conductor_eq k x m hm (hx.not_dvd_pole hne) ho] at hu
  omega

omit [Finite k] [CharP k 3] in
theorem truncate_difference (a b : Vector k n) (i : Fin (n+1))
    (he : ∀ j : Fin (n+1), j.val < i.val → a.coeff j = b.coeff j) :
    TruncatedWittVector.truncate (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)) a =
      TruncatedWittVector.truncate (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)) b +
        last i.val (a.coeff i - b.coeff i) := by
  ext1 j
  rw [add_last_coeff,TruncatedWittVector.coeff_truncate,TruncatedWittVector.coeff_truncate,
    last_coeff]
  split_ifs with hj
  · have hj' : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)) j = i :=
      Fin.ext (by rw [hj];rfl)
    rw [hj']
    abel
  rw [add_zero]
  exact he _ (by rw [Fin.val_castLE]; exact lt_of_not_ge (fun h => hj (Fin.eq_last_of_not_lt (not_lt_of_ge h))))

theorem standard_separates (a b : Vector k n) (ha : Standard a) (hb : Standard b)
    (h : ∀ x ∈ unitFiltration k⸨X⸩ 1, character a x = character b x) : a = b := by
  suffices ∀ r : ℕ, ∀ i : Fin (n+1), i.val = r → a.coeff i = b.coeff i from
    TruncatedWittVector.ext (fun i => this i.val i rfl)
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro i hi
    apply sub_eq_zero.mp
    apply ((ha i).sub (hb i)).eq_zero_of_tame
    intro x hx
    have hd := truncate_difference a b i fun j hj => ih j.val (hi ▸ hj) j rfl
    have hc := congrArg (fun t : Vector k i.val => character t x) hd
    rw [character_add,character_last,ContinuousMonoidHom.mul_apply,character_truncate a (Nat.le_of_lt_succ i.isLt),
      character_truncate b (Nat.le_of_lt_succ i.isLt),ContinuousMonoidHom.pow_apply,ContinuousMonoidHom.pow_apply,
      h x hx] at hc
    exact mul_left_cancel (hc.symm.trans (mul_one _).symm)

end
end GL3LLC.WittPolar
