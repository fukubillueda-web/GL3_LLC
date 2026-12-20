import GL3LLC.IwahoriFourier
import GL3LLC.CubicResidueData

/-!
# Stability of uniformizer powers in the cubic Iwahori order

For `lem:strict-kappa-stability`, powers of two matrices which agree
to a given relative depth retain that precision, even at negative
exponents. Conversely, a congruence of inverse m-th powers detects the
full precision of the uniformizers when three does not divide m.

The leading part of a matrix of depth one is a weighted cyclic shift.
Its cube is scalar. Subsequent cubings improve the relative precision
in residue characteristic three, and a Bézout identity recovers the
original matrices. This argument does not require them to commute.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StrictMatrixUniformizer

open GodementJacquet Section17IwahoriPowers

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "L" => InIwahoriPower F

/-- Relative precision is retained when multiplying pairs of
approximations of possibly different depths. -/
theorem mul_sub_mem {d e l : ℤ} {X Y Z W : Mat F} (hX : L d X) (hW : L e W)
    (hXY : L (l + d) (X - Y)) (hZW : L (l + e) (Z - W)) :
    L (l + (d + e)) (X * Z - Y * W) := by
  have ha := IwahoriTraceDual.mul_mem F hX hZW
  have hb := IwahoriTraceDual.mul_mem F hXY hW
  rw [show d + (l + e) = l + (d + e) by omega] at ha
  rw [add_assoc] at hb
  simpa only [mul_sub, sub_mul, sub_add_sub_cancel] using IwahoriUnits.add_mem F ha hb

theorem pow_mem (d : ℤ) (X : Mat F) (hX : L d X) (n : ℕ) : L (d * n) (X ^ n) := by
  induction n with
  | zero => simpa using IwahoriUnits.one_mem_order F
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact IwahoriTraceDual.mul_mem F ih hX

theorem pow_sub_mem (d l : ℤ) (X Y : Mat F)
    (hX : L d X) (hY : L d Y) (hXY : L (l + d) (X - Y)) (n : ℕ) :
    L (l + d * n) (X ^ n - Y ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, sub_self]
    intro i j
    exact zero_mem _
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact mul_sub_mem F (pow_mem F d X hX n) hY ih hXY

theorem inv_sub_mem (d l : ℤ) (P Q : Group3 F)
    (hPi : L (-d) (P⁻¹).val) (hQi : L (-d) (Q⁻¹).val)
    (hsub : L (l + d) (P.val - Q.val)) :
    L (l + -d) ((P⁻¹).val - (Q⁻¹).val) := by
  have h := IwahoriTraceDual.mul_mem F
    (IwahoriTraceDual.mul_mem F hPi (IwahoriUnits.neg_mem F hsub)) hQi
  rwa [show -d + (l + d) + -d = l + -d by omega, neg_sub, mul_sub, sub_mul,
    Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one] at h

/-- A unit and its inverse with opposite depth bounds have the predicted
bounds on every integer power. -/
theorem zpow_mem (d : ℤ) (P : Group3 F)
    (hP : L d P.val) (hPi : L (-d) (P⁻¹).val) (v : ℤ) :
    L (d * v) (P ^ v).val := by
  rcases Int.eq_nat_or_neg v with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact pow_mem F d _ hP n
  · rw [zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val, mul_neg, ← neg_mul]
    exact pow_mem F (-d) _ hPi n

/-- Telescoping for arbitrary positive and negative powers and any depth. -/
theorem zpow_sub_mem (d l : ℤ) (P Q : Group3 F)
    (hP : L d P.val) (hPi : L (-d) (P⁻¹).val)
    (hQ : L d Q.val) (hQi : L (-d) (Q⁻¹).val)
    (hsub : L (l + d) (P.val - Q.val)) (v : ℤ) :
    L (l + d * v) ((P ^ v).val - (Q ^ v).val) := by
  rcases Int.eq_nat_or_neg v with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact pow_sub_mem F d l _ _ hP hQ hsub n
  · rw [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow, zpow_natCast, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_neg, ← neg_mul]
    exact pow_sub_mem F (-d) l _ _ hPi hQi (inv_sub_mem F d l P Q hPi hQi hsub) n

/-- Keep only those entries that survive from layer one to layer two. -/
private def shift (X : Mat F) : Mat F :=
  Matrix.of fun i j => if entryDepth 1 i j = entryDepth 2 i j then 0 else X i j

private theorem shift_error (X : Mat F) (hX : L 1 X) : L 2 (X - shift F X) := by
  intro i j
  simp only [Matrix.sub_apply, shift, Matrix.of_apply]
  split
  · rename_i he
    rw [sub_zero, ← he]
    exact hX i j
  · rw [sub_self]
    exact zero_mem _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem shift_cube (X : Mat F) :
    shift F X ^ 3 = algebraMap F (Mat F) (X 0 1 * X 1 2 * X 2 0) := by
  ext i j
  rw [pow_succ _ 2, sq, Matrix.algebraMap_eq_diagonal]
  fin_cases i <;>
    fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, shift, entryDepth]
        <;> ring!

/-- The cube of any matrix in the first layer acts by a scalar modulo
the fourth layer. -/
theorem cube_scalar (X : Mat F) (hX : L 1 X) :
    ∃ a : F, L 3 (algebraMap F (Mat F) a) ∧
      L 4 (X ^ 3 - algebraMap F (Mat F) a) := by
  have hE := shift_error F X hX
  have hS : L 1 (shift F X) := by
    simpa only [sub_sub_cancel] using IwahoriUnits.sub_mem F hX
      (inIwahoriPower_antitone F (by decide : (1 : ℤ) ≤ 2) hE)
  refine ⟨X 0 1 * X 1 2 * X 2 0, ?_, ?_⟩
  · rw [← shift_cube]
    exact pow_mem F 1 _ hS 3
  · rw [← shift_cube]
    exact pow_sub_mem F 1 1 _ _ hX hS hE 3

private theorem three_mem (hchar : residueCharacteristic F = 3) : L 1 (3 : Mat F) := by
  have h3 : (3 : ResidueField F) = 0 := by
    rw [← Nat.cast_three, ringChar.spec]
    change residueCharacteristic F ∣ 3
    rw [hchar]
  have h : (3 : F) ∈ lattice F 1 := by
    have ht := (residueMap_eq_zero_iff F ((3 : ℕ) : ringOfIntegers F)).mp
      (by rw [map_natCast, Nat.cast_three, h3])
    rwa [Subring.coe_natCast, Nat.cast_three] at ht
  intro i j
  rw [← Nat.cast_three, Matrix.natCast_apply]
  by_cases he : i = j
  · subst j
    simpa [entryDepth_one] using h
  · simp [he]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem scalar_cube (a : F) (U : Mat F) :
    let C := algebraMap F (Mat F) a
    (C + U) ^ 3 = U ^ 3 + C * U ^ 2 * 3 + C ^ 2 * U * 3 + C ^ 3 := by
  intro C
  have h : Commute C U := Algebra.commutes a U
  rw [h.add_pow 3]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Near a scalar leading term, cubing improves a positive relative
congruence by at least one layer. The two errors from the scalar need
not commute with each other. -/
theorem cube_improves (hchar : residueCharacteristic F = 3) (d l : ℤ) (hl : 0 < l)
    (X Y : Mat F) (a : F) (hC : L d (algebraMap F (Mat F) a))
    (hx : L (d + 1) (X - algebraMap F (Mat F) a)) (hxy : L (l + d) (X - Y)) :
    L (l + 1 + d * 3) (X ^ 3 - Y ^ 3) := by
  let C := algebraMap F (Mat F) a
  let U := X - C
  let V := Y - C
  have hu : L (d + 1) U := hx
  have hv : L (d + 1) V := by
    have he := IwahoriUnits.sub_mem F hu (inIwahoriPower_antitone F (by omega) hxy)
    convert he using 1
    unfold U V
    abel
  have huv : L (l + d) (U - V) := by
    simpa only [U, V, sub_sub_sub_cancel_right] using hxy
  have huv' : L (l - 1 + (d + 1)) (U - V) := by
    rw [show l - 1 + (d + 1) = l + d by omega]
    exact huv
  have h₁ := IwahoriTraceDual.mul_mem F
    (IwahoriTraceDual.mul_mem F (pow_mem F d C hC 2) huv) (three_mem F hchar)
  have h₂ := IwahoriTraceDual.mul_mem F
    (IwahoriTraceDual.mul_mem F hC (pow_sub_mem F _ _ U V hu hv huv' 2)) (three_mem F hchar)
  have h₃ := pow_sub_mem F _ _ U V hu hv huv' 3
  have hdiff : X ^ 3 - Y ^ 3 =
      (U ^ 3 - V ^ 3) + C * (U ^ 2 - V ^ 2) * 3 + C ^ 2 * (U - V) * 3 := by
    calc
      X ^ 3 - Y ^ 3 = (C + U) ^ 3 - (C + V) ^ 3 := by
        rw [show C + U = X from add_sub_cancel _ _, show C + V = Y from add_sub_cancel _ _]
      _ = _ := by
        unfold C
        rw [scalar_cube, scalar_cube]
        simp only [mul_sub, sub_mul]
        abel
  rw [hdiff]
  exact IwahoriUnits.add_mem F
    (IwahoriUnits.add_mem F (inIwahoriPower_antitone F (by omega) h₃)
      (inIwahoriPower_antitone F (by omega) h₂))
    (inIwahoriPower_antitone F (by omega) h₁)

private def scalarLeading (d : ℤ) (X : Mat F) : Prop :=
  ∃ a : F, L d (algebraMap F (Mat F) a) ∧ L (d + 1) (X - algebraMap F (Mat F) a)

private theorem scalarLeading_cube (d : ℤ) (X : Mat F) (hx : L d X)
    (hs : scalarLeading F d X) : scalarLeading F (d * 3) (X ^ 3) := by
  obtain ⟨a, ha, he⟩ := hs
  refine ⟨a ^ 3, ?_, ?_⟩
  · rw [map_pow]
    exact pow_mem F _ _ ha 3
  · rw [map_pow, add_comm]
    rw [add_comm] at he
    exact pow_sub_mem F d 1 _ _ hx ha he 3

/-- Each additional cubing beyond the first gains one layer, so positive
powers of three give arbitrarily high relative precision. -/
theorem iterated_cube_sub_mem (hchar : residueCharacteristic F = 3)
    (X Y : Mat F) (hX : L 1 X) (hY : L 1 Y) (hXY : L 2 (X - Y)) (n : ℕ) :
    let r : ℕ := 3 ^ (n + 1)
    L ((n : ℤ) + 1 + r) (X ^ r - Y ^ r) := by
  have h (j : ℕ) :
      let r : ℕ := 3 ^ (j + 1)
      scalarLeading F (r : ℤ) (X ^ r) ∧ L ((j : ℤ) + 1 + r) (X ^ r - Y ^ r) := by
    induction j with
    | zero =>
      simp only [pow_one, Nat.cast_zero, zero_add, Nat.cast_ofNat]
      exact ⟨cube_scalar F X hX, pow_sub_mem F 1 1 X Y hX hY hXY 3⟩
    | succ j ih =>
      let r : ℕ := 3 ^ (j + 1)
      have hxr : L (r : ℤ) (X ^ r) := by simpa using pow_mem F 1 X hX r
      have hlead := scalarLeading_cube F (r : ℤ) (X ^ r) hxr ih.1
      obtain ⟨a, ha, he⟩ := ih.1
      have hdiff := cube_improves F hchar (r : ℤ) ((j : ℤ) + 1) (by omega)
        (X ^ r) (Y ^ r) a ha he ih.2
      dsimp only
      rw [pow_succ 3 (j + 1), pow_mul, pow_mul, Nat.cast_mul, Nat.cast_succ, Nat.cast_ofNat]
      exact ⟨hlead, hdiff⟩
  exact (h n).2

private theorem power_of_close_power (P Q : Group3 F)
    (hP : L 1 P.val) (hPi : L (-1) (P⁻¹).val)
    (hQ : L 1 Q.val) (hQi : L (-1) (Q⁻¹).val)
    (l r : ℤ) (hr : L (l + r) ((P ^ r).val - (Q ^ r).val)) (u : ℤ) :
    L (l + r * u) ((P ^ (r * u)).val - (Q ^ (r * u)).val) := by
  rw [zpow_mul, zpow_mul]
  refine zpow_sub_mem F r l _ _ ?_ ?_ ?_ ?_ hr u
  · simpa only [one_mul] using zpow_mem F 1 P hP hPi r
  · simpa only [one_mul, zpow_neg] using zpow_mem F 1 P hP hPi (-r)
  · simpa only [one_mul] using zpow_mem F 1 Q hQ hQi r
  · simpa only [one_mul, zpow_neg] using zpow_mem F 1 Q hQ hQi (-r)

/-- Combine congruences at two coprime exponents by a Bézout identity.
The second exponent is a sufficiently large power of three. -/
theorem uniformizer_sub_mem (hchar : residueCharacteristic F = 3)
    (m : ℕ) (hp : ¬ 3 ∣ m) (l : ℤ) (hl : 0 < l) (P Q : Group3 F)
    (hP : L 1 P.val) (hPi : L (-1) (P⁻¹).val)
    (hQ : L 1 Q.val) (hQi : L (-1) (Q⁻¹).val)
    (hsub : L 2 (P.val - Q.val))
    (hm : L (l - m) ((P ^ (-(m : ℤ))).val - (Q ^ (-(m : ℤ))).val)) :
    L (l + 1) (P.val - Q.val) := by
  let n := (l - 1).toNat
  let r : ℕ := 3 ^ (n + 1)
  have hr : L (l + r) ((P ^ (r : ℤ)).val - (Q ^ (r : ℤ)).val) := by
    rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    have hc := iterated_cube_sub_mem F hchar P.val Q.val hP hQ hsub n
    have hn : (n : ℤ) + 1 = l := by unfold n; omega
    change L ((n : ℤ) + 1 + r) (P.val ^ r - Q.val ^ r) at hc
    rwa [hn] at hc
  have hcop : m.Coprime r :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hp).symm).pow_right (n + 1)
  obtain ⟨u, v, he⟩ : ∃ u v : ℤ, -(m : ℤ) * u + (r : ℤ) * v = 1 := by
    refine ⟨-Nat.gcdA m r, Nat.gcdB m r, ?_⟩
    rw [neg_mul_neg, ← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  rw [sub_eq_add_neg] at hm
  have hu := power_of_close_power F P Q hP hPi hQ hQi _ _ hm u
  have hv := power_of_close_power F P Q hP hPi hQ hQi _ _ hr v
  have h₁ : L (-(m : ℤ) * u) (P ^ (-(m : ℤ) * u)).val := by
    simpa only [one_mul] using zpow_mem F 1 P hP hPi (-(m : ℤ) * u)
  have h₂ : L ((r : ℤ) * v) (Q ^ ((r : ℤ) * v)).val := by
    simpa only [one_mul] using zpow_mem F 1 Q hQ hQi ((r : ℤ) * v)
  have h := mul_sub_mem F h₁ h₂ hu hv
  rwa [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, he, zpow_one, zpow_one] at h

/-- A congruence of the inverse m-th powers determines all relative
integer-power congruences once the leading terms of the uniformizers agree. -/
theorem uniformizer_powers (hchar : residueCharacteristic F = 3)
    (m : ℕ) (hp : ¬ 3 ∣ m) (l : ℤ) (hl : 0 < l) (P Q : Group3 F)
    (hP : L 1 P.val) (hPi : L (-1) (P⁻¹).val)
    (hQ : L 1 Q.val) (hQi : L (-1) (Q⁻¹).val)
    (hsub : L 2 (P.val - Q.val))
    (hm : L (l - m) ((P ^ (-(m : ℤ))).val - (Q ^ (-(m : ℤ))).val)) (v : ℤ) :
    L (l + v) ((P ^ v).val - (Q ^ v).val) := by
  have hu := uniformizer_sub_mem F hchar m hp l hl P Q hP hPi hQ hQi hsub hm
  simpa only [one_mul] using zpow_sub_mem F 1 l P Q hP hPi hQ hQi hu v

end GL3LLC.StrictMatrixUniformizer
