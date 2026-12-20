import GL3LLC.FourierTamePower
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# An odd Galois closure for the thirteenth power cover

For an involution and a nonzero root, the ratio of its conjugate to
itself is a thirteenth root of unity sent to its inverse. Its orbit
sum under cubing belongs to the prime field. Comparing this sum with
the inverse orbit sum forces the ratio to be one.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.TamePower

open Polynomial

noncomputable section

section Oddness

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private theorem fixes_cube_fixed (σ : L ≃ₐ[F] L) (s : L) (hs : s^3 = s) : σ s = s := by
  have h : s * (s-1) * (s+1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [h, map_zero]
    rw [sub_eq_zero.mp h, map_one]
  rw [show s = -1 from eq_neg_of_add_eq_zero_left h, map_neg, map_one]

/-- On thirteenth roots of unity in characteristic three, a field
automorphism can act by inversion only at the identity. -/
theorem root_eq_one [CharP L 3] (σ : L ≃ₐ[F] L) (z : L) (hz : z^13 = 1)
    (hσ : σ z * z = 1) : z = 1 := by
  have h27 : z^27 = z := by
    rw [show 27 = 13*2+1 by decide, pow_succ, pow_mul, hz, one_pow, one_mul]
  have hs : σ (z + z^3 + z^9) = z + z^3 + z^9 := by
    apply fixes_cube_fixed
    rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul]
    norm_num
    rw [h27]
    ring
  have h1 : σ z = z^12 := by
    calc
      σ z = σ z * z^13 := by rw [hz, mul_one]
      _ = z^12 := by rw [pow_succ' z 12, ← mul_assoc, hσ, one_mul]
  have h3 : (σ z)^3 = z^10 := by
    rw [h1, ← pow_mul, show 12*3 = 13*2+10 by decide, pow_add, pow_mul, hz, one_pow, one_mul]
  have h9 : (σ z)^9 = z^4 := by
    rw [show 9 = 3*3 by decide, pow_mul, h3, ← pow_mul, show 10*3 = 13*2+4 by decide,
      pow_add, pow_mul, hz, one_pow, one_mul]
  rw [map_add, map_add, map_pow, map_pow, h3, h9, h1] at hs
  have hp : (1-z)*(1-z^3)*(1-z^9) = 0 := by linear_combination hs - hz
  have he : (1-z)^13 = 0 := by
    rw [show 13 = 1+3+3*3 by decide, pow_add, pow_add, pow_one, pow_mul, sub_pow_char,
      sub_pow_char, one_pow, one_pow, ← pow_mul]
    exact hp
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)).symm

/-- The splitting field of a nonzero thirteenth radical in characteristic
three has odd degree. -/
theorem odd_splitting_degree (F L : Type*) [Field F] [Field L] [Algebra F L] [CharP F 3]
    (t : F) (ht : t ≠ 0) [IsSplittingField F L (X^13 - C t)] :
    Odd (Module.finrank F L) := by
  letI : CharP L 3 :=
    (RingHom.charP_iff (algebraMap F L) (algebraMap F L).injective 3).mp inferInstance
  letI := IsSplittingField.finiteDimensional L (X^13 - C t)
  letI : IsGalois F L := IsGalois.of_separable_splitting_field
    (separable_X_pow_sub_C (n := 13) t
      ((CharP.cast_eq_zero_iff F 3 13).not.mpr (by decide)) ht)
  rw [← IsGalois.card_aut_eq_finrank, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro he
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 2 he
  have hsq : σ * σ = 1 := by rw [← sq, ← hσ, pow_orderOf_eq_one]
  have heq : σ.toAlgHom = (1 : L ≃ₐ[F] L).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L (X^13 - C t))
    intro x hx
    change σ x = x
    have hx' := (mem_rootSet.mp hx).2
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hx'
    have ht' := (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr ht
    have hn : x ≠ 0 := fun h => ht' (by rw [← hx', h, zero_pow (by decide : 13 ≠ 0)])
    apply (div_eq_one_iff_eq hn).mp
    apply root_eq_one σ
    · rw [div_pow, ← map_pow, hx', σ.commutes, div_self ht']
    have hσx : σ x ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hn
    rw [map_div₀, ← AlgEquiv.mul_apply, hsq, AlgEquiv.one_apply]
    field_simp
  have h1 : σ = 1 := AlgEquiv.ext fun x => DFunLike.congr_fun heq x
  rw [h1, orderOf_one] at hσ
  contradiction

end Oddness

open LaurentEmbedding

/-- An odd-degree finite Galois extension containing the thirteenth
power cover. -/
theorem exists_odd_galois (k : Type) [Field k] [CharP k 3] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k⸨X⸩ L) (_ : Module.Finite k⸨X⸩ L)
      (_ : IsGalois k⸨X⸩ L),
      Odd (Module.finrank k⸨X⸩ L) ∧ Nonempty (FieldExt k 13 (by decide) →ₐ[k⸨X⸩] L) := by
  let t : k⸨X⸩ := HahnSeries.single 1 1
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let p : k⸨X⸩[X] := X^13 - C t
  let L := p.SplittingField
  letI := IsSplittingField.finiteDimensional L p
  have hs : p.Separable := separable_X_pow_sub_C t
    ((CharP.cast_eq_zero_iff k⸨X⸩ 3 13).not.mpr (by decide)) ht
  letI : IsGalois k⸨X⸩ L := IsGalois.of_separable_splitting_field hs
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    odd_splitting_degree k⸨X⸩ L t ht, ?_⟩
  have hd : (p.map (algebraMap k⸨X⸩ L)).degree ≠ 0 := by
    rw [degree_map, show p = X^13 - C t from rfl, degree_X_pow_sub_C (by decide)]
    norm_num
  obtain ⟨x, hx⟩ := (IsSplittingField.splits L p).exists_eval_eq_zero hd
  rw [eval_map_algebraMap] at hx
  let T := param k 13
  let hT := positive k 13 (by decide)
  let pb := powerBasis T hT (Extension.identify T hT) (Extension.algebraMap_apply T hT)
  have hm : minpoly k⸨X⸩ pb.gen = p := minpoly_uniformizer k 13 (by decide)
  exact ⟨pb.lift x (by rwa [hm])⟩

end

end GL3LLC.Fourier.TamePower
