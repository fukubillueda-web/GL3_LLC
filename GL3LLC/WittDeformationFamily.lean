import GL3LLC.WittFiltration
import GL3LLC.WittDeformationTerm
import GL3LLC.WittResidual

/-!
# The polynomial Witt family for cubic deformation

The new Witt monomial changes the relative differential at weight m-1.
Solving the critical equation over the polynomial ring gives an explicit
Laurent series. Correcting the last coordinate by this series lowers the
filtration bound over the entire affine line, before specialization.
-/

open scoped LaurentSeries

namespace GL3LLC.WittPolar

open HahnSeries

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

section Last

/-- A Laurent series placed in the last Witt coordinate over an
arbitrary commutative coefficient ring. -/
def ringLast (n : ℕ) (x : R⸨X⸩) : TruncatedWittVector 3 (n+1) R⸨X⸩ :=
  TruncatedWittVector.mk 3 fun i => if i = Fin.last n then x else 0

theorem ringLast_coeff (n : ℕ) (x : R⸨X⸩) (i : Fin (n+1)) :
    (ringLast n x).coeff i = if i = Fin.last n then x else 0 := rfl

theorem ringLast_eq_last {k : Type} [Field k] (n : ℕ) (x : k⸨X⸩) :
    ringLast n x = last n x := rfl

theorem ringLast_map (f : R →+* S) (n : ℕ) (x : R⸨X⸩) :
    mapW (n+1) (WittLift.map f) (ringLast n x) = ringLast n (WittLift.map f x) := by
  ext1 i
  rw [mapW_coeff,ringLast_coeff,ringLast_coeff]
  split <;> simp

private theorem ringLast_truncate (n : ℕ) (x : WittVector 3 R⸨X⸩) :
    WittVector.truncate (n+1) (WittVector.verschiebung^[n] x) = ringLast n (x.coeff 0) := by
  ext1 i
  rw [WittVector.coeff_truncate,ringLast_coeff]
  split_ifs with hi
  · rw [hi, Fin.val_last]
    simpa only [zero_add] using WittVector.iterate_verschiebung_coeff x n 0
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ (by_contra fun h => hi (Fin.eq_last_of_not_lt h))

theorem ringLast_add (n : ℕ) (x y : R⸨X⸩) :
    ringLast n (x+y) = ringLast n x + ringLast n y := by
  let X := WittVector.mk 3 (fun _ => x)
  let Y := WittVector.mk 3 (fun _ => y)
  have h (r : ℕ) : WittVector.verschiebung^[r] (X+Y) =
      WittVector.verschiebung^[r] X + WittVector.verschiebung^[r] Y := by
    induction r with
    | zero => rfl
    | succ r ih => simp only [Function.iterate_succ_apply',ih,map_add]
  have he := congrArg (WittVector.truncate (n+1)) (h n)
  rw [map_add,ringLast_truncate,ringLast_truncate,ringLast_truncate,WittVector.add_coeff_zero] at he
  exact he

theorem ringLast_sub (n : ℕ) (x y : R⸨X⸩) :
    ringLast n (x-y) = ringLast n x - ringLast n y := by
  rw [eq_sub_iff_add_eq, ← ringLast_add, sub_add_cancel]

theorem ringFil_ringLast_iff (n N : ℕ) (x : R⸨X⸩) :
    RingFil N (ringLast n x) ↔ -(N:ℤ) ≤ x.order := by
  constructor
  · intro h
    simpa [ringLast_coeff] using h (Fin.last n)
  intro h i
  rw [ringLast_coeff]
  split_ifs with hi
  · simpa [hi] using h
  simp

theorem relativeD_ringLast (n : ℕ) (x : R⸨X⸩) :
    relativeD (ringLast n x) = LaurentSeries.derivative R x := by
  rw [relativeD_eq_sum, Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · rw [Fin.val_last,ringLast_coeff,if_pos rfl,Nat.sub_self,pow_zero,Nat.sub_self,pow_zero,
      one_mul,WittLift.derivation_apply]
  intro i _ hi
  rw [ringLast_coeff, if_neg hi, map_zero, mul_zero]

end Last

section Deformation

variable {k : Type} [Field k] {n : ℕ}

/-- The Witt vector family over the affine line, at distance e from the last coordinate. -/
def deformed (a : Vector k n) (e l : ℕ) : TruncatedWittVector 3 (n+1) (Polynomial k)⸨X⸩ :=
  mapW (n+1) (WittLift.map Polynomial.C) a + spike n e l Polynomial.X

/-- The critical Laurent coefficient in the family. The inverse of m
is taken in the ground field before forming the polynomial. -/
def deformedBeta (a : Vector k n) (m e l : ℕ) : (Polynomial k)⸨X⸩ :=
  WittLift.map Polynomial.C (critical a m) -
    single (1-(m:ℤ)) (Polynomial.C ((l:k)/(m:k)) * Polynomial.X^(3^e:ℕ))

variable (a : Vector k n) (m e l : ℕ) (ha : Standard a) (hm : m = weight a)
  (hpos : 0 < m) (hp : ¬ 3 ∣ m) (he : e ≤ n) (hml : m-1 = 3^e*l) (hl : 0 < l)

include hm he hml in
theorem deformed_fil : RingFil m (deformed a e l) := by
  have hf := (fil_iff_weight_le m a).mpr hm.ge
  have hs : RingFil (m-1) (spike n e l (Polynomial.X : Polynomial k)) :=
    spike_fil n e l _ he m hml
  exact (hf.ringFil.map Polynomial.C).add (hs.mono (by omega))

variable [CharP k 3]

theorem map_single (f : R →+* S) (j : ℤ) (x : R) :
    WittLift.map f (single j x) = single j (f x) := by
  ext i
  rw [WittLift.map_coeff,coeff_single,coeff_single]
  split <;> simp

include hp he hml hl in
/-- The relative critical identity, with the natural number m acting
inside the Laurent ring over k[X]. -/
theorem deformed_identity :
    single 1 1 * relativeD (deformed a e l) =
      (m : (Polynomial k)⸨X⸩) * deformedBeta a m e l := by
  have hmk : (m : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 m).mp hp
  have hu : (m : k⸨X⸩) ≠ 0 := single_ne_zero hmk
  have hb : single 1 1 * D a = (m : k⸨X⸩) * critical a m := by
    rw [critical, mul_div_cancel₀ _ hu]
  have hc := congrArg (WittLift.map (Polynomial.C : k →+* Polynomial k)) hb
  rw [map_mul,map_mul,map_single,map_one,map_natCast] at hc
  have hcoef : (m : Polynomial k) * Polynomial.C ((l:k)/(m:k)) = (l : Polynomial k) := by
    rw [← map_natCast (Polynomial.C : k →+* Polynomial k), ← map_mul, mul_div_cancel₀ _ hmk,
      map_natCast]
  rw [deformed, relativeD_add_spike _ _ _ _ he m hml hl, relativeD_map, relativeD_eq_D,
    mul_add, hc, deformedBeta, mul_sub]
  rw [sub_eq_add_neg (_ * _ : (Polynomial k)⸨X⸩)]
  congr 1
  rw [single_mul_single, one_mul, ← single_zero_natCast, single_mul_single, zero_add,
    ← mul_assoc, hcoef, neg_mul, single_neg, sub_eq_add_neg]

include ha hm hpos hp he hml in
/-- After the critical last-coordinate correction the whole polynomial
family lies in the preceding layer of the Witt filtration. -/
theorem deformed_residual_fil :
    RingFil (m-1) (deformed a e l + ringLast n (deformedBeta a m e l)) := by
  have hbase : Fil (m-1) (a + last n (critical a m)) := by
    rw [fil_iff_weight_le]
    have := residual_weight_lt a m ha hm hpos hp
    omega
  have hC := hbase.ringFil.map Polynomial.C
  rw [map_add, ← ringLast_eq_last, ringLast_map] at hC
  have hs : RingFil (m-1) (spike n e l (Polynomial.X : Polynomial k)) :=
    spike_fil n e l _ he m hml
  have ht (y : Polynomial k) : RingFil (m-1) (ringLast n (single (1-(m:ℤ)) y)) := by
    rw [ringFil_ringLast_iff]
    by_cases hy : y = 0
    · simp [hy]
    rw [order_single hy]
    omega
  rw [deformed, deformedBeta, ringLast_sub, ← add_sub_assoc, add_right_comm]
  exact (hC.add hs).sub (ht _)

end Deformation

section Specialization

variable {k : Type} [Field k] {n : ℕ}

theorem map_deformed (f : Polynomial k →+* R) (a : Vector k n) (e l : ℕ) :
    mapW (n+1) (WittLift.map f) (deformed a e l) =
      mapW (n+1) (WittLift.map (f.comp Polynomial.C)) a + spike n e l (f Polynomial.X) := by
  rw [deformed, map_add, spike_map]
  rfl

theorem map_deformedBeta (f : Polynomial k →+* R) (a : Vector k n) (m e l : ℕ) :
    WittLift.map f (deformedBeta a m e l) =
      WittLift.map (f.comp Polynomial.C) (critical a m) -
        single (1-(m:ℤ)) (f (Polynomial.C ((l:k)/(m:k))) * (f Polynomial.X)^(3^e:ℕ)) := by
  rw [deformedBeta, map_sub, map_single, map_mul, map_pow]
  rfl

@[simp] theorem deformed_zero (a : Vector k n) (e l : ℕ) :
    mapW (n+1) (WittLift.map (Polynomial.evalRingHom (0 : k))) (deformed a e l) = a := by
  rw [map_deformed, Polynomial.coe_evalRingHom, Polynomial.eval_X, spike_zero, add_zero]
  ext1 i
  ext j
  rw [mapW_coeff, WittLift.map_coeff, RingHom.comp_apply, Polynomial.coe_evalRingHom,
    Polynomial.eval_C]

@[simp] theorem deformedBeta_zero (a : Vector k n) (m e l : ℕ) :
    WittLift.map (Polynomial.evalRingHom (0 : k)) (deformedBeta a m e l) = critical a m := by
  rw [map_deformedBeta, Polynomial.coe_evalRingHom, Polynomial.eval_X, zero_pow (by positivity),
    mul_zero, map_zero, sub_zero]
  ext j
  rw [WittLift.map_coeff, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]

end Specialization

end
end GL3LLC.WittPolar
