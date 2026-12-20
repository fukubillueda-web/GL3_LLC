import GL3LLC.WittStandard
import GL3LLC.WittFiltration

/-!
# Primitive Witt characters without changing principal-unit values

Truncation controls the exponent of the Weil character. If its top power
is trivial, adding a constant vector of filtration zero makes the cyclic
quotient have order equal to three raised to the full Witt length.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open Fourier HahnSeries LocalWeil

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n m : ℕ}

/-- The last possible nontrivial power only sees the first Witt coordinate. -/
theorem character_top_power (A : Vector k n) :
    character A ^ (3 ^ n : ℕ) = asChar k (A.coeff 0) := by
  have h := character_truncate A (Nat.zero_le n)
  rw [Nat.sub_zero] at h
  rw [← h, ← character_last 0]
  congr 1
  ext1 i
  have hi : i = Fin.last 0 := Subsingleton.elim _ _
  rw [hi, TruncatedWittVector.coeff_truncate, last_coeff_last]
  rfl

theorem character_exponent (A : Vector k n) :
    character A ^ (3 ^ (n + 1) : ℕ) = 1 := by
  rw [pow_succ, pow_mul, character_top_power, pow_succ, sq,
    ← asChar_add, ← asChar_add]
  have hthree : (3 : k⸨X⸩) = 0 := CharP.cast_eq_zero _ 3
  rw [show A.coeff 0 + A.coeff 0 + A.coeff 0 = 0 by
    linear_combination A.coeff 0 * hthree, asChar_zero]

theorem lift_character_range_le (A : Vector k n) :
    (lift k⸨X⸩ (character A)).range ≤ rootsOfUnity (3 ^ (n + 1)) ℂ := by
  rintro _ ⟨g, rfl⟩
  rw [mem_rootsOfUnity, lift_apply, ← ContinuousMonoidHom.pow_apply, character_exponent]
  rfl

theorem lift_character_cyclic (A : Vector k n) :
    IsCyclic (W k⸨X⸩ ⧸ (lift k⸨X⸩ (character A)).ker) := by
  have h := lift_character_range_le A
  letI := isCyclic_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  exact isCyclic_of_surjective (QuotientGroup.quotientKerEquivRange _).symm
    (QuotientGroup.quotientKerEquivRange _).symm.surjective

theorem lift_character_index (A : Vector k n) (ha : character A ^ (3 ^ n : ℕ) ≠ 1) :
    (lift k⸨X⸩ (character A)).ker.index = 3 ^ (n + 1) := by
  have hd := Subgroup.card_dvd_of_le (lift_character_range_le A)
  rw [(Complex.isPrimitiveRoot_exp _ (by positivity)).card_rootsOfUnity] at hd
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  rw [Subgroup.index_ker, he]
  by_cases h : j = n + 1
  · rw [h]
  have hdiv := Nat.pow_dvd_pow 3 (show j ≤ n by omega)
  rw [← he] at hdiv
  obtain ⟨d, hd⟩ := hdiv
  exfalso
  apply ha
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := (reciprocity k⸨X⸩).1 x
  rw [ContinuousMonoidHom.pow_apply, hd, pow_mul]
  let φ := lift k⸨X⸩ (character A)
  have hpow : (character A (recMap k⸨X⸩ g)) ^ Nat.card φ.range = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := φ.rangeRestrict g))
  rw [hpow, one_pow]
  rfl

/-- A constant vector with nontrivial first Artin–Schreier character changes
the order of the unramified part when the original top power was trivial. -/
theorem exists_constant_primitive (k : Type) [Field k] [Finite k] [CharP k 3] (n : ℕ) :
    ∃ Z : Vector k n, Fil 0 Z ∧ D Z = 0 ∧ character Z ^ (3 ^ n : ℕ) ≠ 1 := by
  letI := ZMod.algebra k 3
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 3) k 1
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact zero_ne_one hx
  let Z : Vector k n := TruncatedWittVector.mk 3 (fun _ => single 0 x)
  have hc (i : Fin (n + 1)) : Z.coeff i = single 0 x := rfl
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro i
    simp [hc, order_single hx0]
  · have hd : LaurentSeries.derivative k (single 0 x) = 0 := by
      apply mul_left_cancel₀ (single_ne_zero (a := (1 : ℤ)) (one_ne_zero : (1 : k) ≠ 0))
      rw [mul_zero]
      change euler k (single 0 x) = 0
      simp [euler_single]
    rw [D_eq_sum]
    simp [term, hc, hd]
  · rw [character_top_power, hc]
    intro h
    let u := Units.mk0 (single (1 : ℤ) (1 : k)) (single_ne_zero one_ne_zero)
    have he : euler k (u : k⸨X⸩) = (u : k⸨X⸩) := by
      change euler k (single 1 1) = single 1 1
      simp [euler_single]
    have hv : asChar k (single 0 x) u = 1 := DFunLike.congr_fun h u
    rw [asChar_euler, he, mul_div_cancel_right₀ _ u.ne_zero, laurentPsi_units,
      coeff_single_same] at hv
    have h' : ZMod.stdAddChar (Algebra.trace (ZMod 3) k x) = 1 := congrArg Units.val hv
    rw [hx, ← (ZMod.stdAddChar (N := 3)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at h'
    exact one_ne_zero h'

/-- Enlarging the unramified part, if needed, makes the cyclic quotient have
full order without altering the filtration, the differential or the character
on principal units. -/
theorem exists_primitive (A : Vector k n) (hf : Fil m A) :
    ∃ C : Vector k n, Fil m C ∧ D C = D A ∧ Represents C (character A) ∧
      (lift k⸨X⸩ (character C)).ker.index = 3 ^ (n + 1) := by
  by_cases h : character A ^ (3 ^ n : ℕ) = 1
  · obtain ⟨Z, hz, hd, hp⟩ := exists_constant_primitive k n
    refine ⟨A + Z, hf.add (hz.mono (Nat.zero_le m)), by rw [D_add, hd, add_zero], ?_,
      lift_character_index _ ?_⟩
    · rw [represents_iff, character_add]
      intro x hx
      rw [ContinuousMonoidHom.mul_apply, hz.trivial x hx, mul_one]
    · rw [character_add, mul_pow, h]
      erw [one_mul]
      exact hp
  · exact ⟨A, hf, rfl, (represents_iff _ _).mpr (fun _ _ => rfl), lift_character_index A h⟩

end

end GL3LLC.WittPolar
