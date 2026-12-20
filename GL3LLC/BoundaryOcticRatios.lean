import GL3LLC.BoundaryQuarticFrobenius

/-!
# Ratios of leading roots of the boundary octic

In characteristic three, translating the square of a leading root by
the cubic coefficient gives a root of the boundary quartic. The signed
difference identity determines the action on a ratio from the action on
the two squares. In particular an automorphism exchanging two squares
sends their ratio of leading roots to its negative inverse.
-/

namespace GL3LLC.BoundaryOcticRatios

open BoundaryConstruction

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  (S N : k) (hN : N ≠ 0)
  (hno : ∀ x : k, x^4 - S*x^3 + N^2 ≠ 0) (u : K)
  (hu : u^4 + (algebraMap k K S)^3 * u + (algebraMap k K N)^2 = 0)
  (v : K) (hv : v^4 + (algebraMap k K S)^3 * v + (algebraMap k K N)^2 = 0)
  (z : K) (hz : z^2 * u = v)

local notation "ι" => algebraMap k K

include hN hu in
theorem root_ne_zero : u ≠ 0 := by
  intro he
  have hn : ι N ≠ 0 := (map_ne_zero_iff _ (ι).injective).mpr hN
  simp [he, hn] at hu

include hu in
theorem map_root (τ : K ≃ₐ[k] K) :
    (τ u)^4 + (ι S)^3 * τ u + (ι N)^2 = 0 := by
  simpa only [map_add, map_pow, map_mul, AlgEquiv.commutes, map_zero] using congrArg τ hu

variable [CharP K 3]

include hu hv in
theorem pair_identity (huv : u ≠ v) :
    u * v * (u-v)^2 = (ι N)^2 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
  rw [mul_left_comm, ← pow_succ', show 2 + 1 = (3:ℕ) from rfl, sub_pow_char (p := 3)]
  linear_combination v * hu - u * hv

include hu hv hz in
theorem ratio_sign (huv : u ≠ v) :
    z * u * (u-v) = ι N ∨ z * u * (u-v) = -ι N := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← pair_identity S N u hu v hv huv, ← hz]
  ring

include hu hv hz in
private theorem fixed_product (τ : K ≃ₐ[k] K) (huv : u ≠ v) :
    τ z * τ u * (τ u - τ v) = z * u * (u-v) := by
  rw [← map_sub, ← map_mul, ← map_mul]
  rcases ratio_sign S N u hu v hv z hz huv with h | h
  · rw [h, AlgEquiv.commutes]
  · rw [h, map_neg, AlgEquiv.commutes]

include hN hu hv hz in
/-- The two squares determine the ratio up to a sign in the base field. -/
theorem ratio_fixed (τ : K ≃ₐ[k] K) (hτu : τ u = u) (hτv : τ v = v) : τ z = z := by
  have hu₀ := root_ne_zero S N hN u hu
  by_cases huv : u = v
  · have h : z^2 = (1 : K)^2 := by
      apply mul_right_cancel₀ hu₀
      rw [hz, one_pow, one_mul, huv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> simp [h]
  have h := fixed_product S N u hu v hv z hz τ huv
  rw [hτu, hτv] at h
  exact mul_right_cancel₀ hu₀ (mul_right_cancel₀ (sub_ne_zero.mpr huv) h)

include hN hu hv hz in
/-- A swap changes the sign as well as inverting the ratio. -/
theorem ratio_swap (τ : K ≃ₐ[k] K) (huv : u ≠ v) (hτu : τ u = v) (hτv : τ v = u) :
    τ z * z = -1 := by
  have h := fixed_product S N u hu v hv z hz τ huv
  rw [hτu, hτv, ← neg_sub u v, mul_neg, ← neg_mul] at h
  have he := mul_right_cancel₀ (sub_ne_zero.mpr huv) h
  have hx : z * u ≠ 0 := by
    apply mul_ne_zero _ (root_ne_zero S N hN u hu)
    intro h₀
    exact root_ne_zero S N hN v hv (by simp [← hz, h₀])
  apply mul_right_cancel₀ hx
  rw [← hz] at he
  linear_combination -he

variable [CharP k 3] [Fintype k]

section
variable [Algebra.IsAlgebraic k K]

local notation "σ" => FiniteField.frobeniusAlgEquivOfAlgebraic k K

include hN hno hu in
/-- The squares of the leading roots have Frobenius orbits of size two. -/
theorem frobenius_pair : σ u ≠ u ∧ σ (σ u) = u := by
  let f : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have hq : (ι S + u)^4 - ι S * (ι S + u)^3 + (ι N)^2 = 0 := by
    rw [show 4 = 3 + 1 by rfl, pow_succ', add_pow_char _ _ 3]
    linear_combination hu
  have hx : f (ι S + u) ∈ (boundaryQuartic S N).rootSet (AlgebraicClosure k) := by
    rw [Polynomial.mem_rootSet_of_ne (BoundaryQuarticFrobenius.monic S N).ne_zero]
    simpa [boundaryQuartic] using congrArg f hq
  obtain ⟨hne, he⟩ := BoundaryQuarticFrobenius.frobenius_pair S N hN hno _ hx
  constructor
  · intro hh
    apply hne
    rw [← map_pow, ← FiniteField.frobeniusAlgEquivOfAlgebraic_apply k K,
      map_add (σ), AlgEquiv.commutes, hh]
  · rw [pow_two (Fintype.card k), pow_mul, ← map_pow, ← map_pow] at he
    have he' : σ (σ (ι S + u)) = ι S + u := f.injective he
    rw [map_add, map_add, AlgEquiv.commutes, AlgEquiv.commutes] at he'
    exact add_left_cancel he'

include hN hno hu hv hz in
theorem frobenius_ratio_twice : σ (σ z) = z :=
  ratio_fixed S N hN u hu v hv z hz (σ * σ)
    (frobenius_pair S N hN hno u hu).2 (frobenius_pair S N hN hno v hv).2

include hN hno hu in
theorem frobenius_ratio_mul (hz' : z^2 * u = σ u) : σ z * z = -1 := by
  obtain ⟨hne, he⟩ := frobenius_pair S N hN hno u hu
  exact ratio_swap S N hN u hu (σ u) (map_root S N u hu σ) z hz' σ hne.symm rfl he

end

variable [Finite K]
local notation "σ" => FiniteField.frobeniusAlgEquivOfAlgebraic k K

include hN hno hu hv hz in
/-- On the pair of squares and the leading ratio, every residue automorphism
acts either trivially or by Frobenius, with the same choice for all three. -/
theorem ratio_action (τ : K ≃ₐ[k] K) :
    (τ u = u ∧ τ v = v ∧ τ z = z) ∨
    (τ u = σ u ∧ τ v = σ v ∧ τ z = σ z) := by
  have hu₂ := (frobenius_pair S N hN hno u hu).2
  have hv₂ := (frobenius_pair S N hN hno v hv).2
  have hz₂ := frobenius_ratio_twice S N hN hno u hu v hv z hz
  obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k K).2 τ
  dsimp only
  generalize n.val = i
  induction i with
  | zero => left; simp
  | succ i ih =>
    rw [pow_succ']
    rcases ih with ⟨hu',hv',hz'⟩ | ⟨hu',hv',hz'⟩
    · right; simp only [AlgEquiv.mul_apply, hu', hv', hz', and_self]
    · left; simp only [AlgEquiv.mul_apply, hu', hv', hz', hu₂, hv₂, hz₂, and_self]

include hN hno hu in
theorem root_action (τ : K ≃ₐ[k] K) : τ u = u ∨ τ u = σ u := by
  rcases ratio_action S N hN hno u hu u hu 1 (by simp) τ with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

include hN hno hu in
theorem root_twice (τ : K ≃ₐ[k] K) : τ (τ u) = u := by
  rcases root_action S N hN hno u hu τ with h | h
  · rw [h, h]
  · have hc : τ (σ u) = σ (τ u) := by
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, map_pow]
    rw [h, hc, h, (frobenius_pair S N hN hno u hu).2]

include hN hno hu hv hz in
theorem ratio_fixed_of_fixed (τ : K ≃ₐ[k] K) (hτu : τ u = u) : τ z = z := by
  rcases ratio_action S N hN hno u hu v hv z hz τ with h | h
  · exact h.2.2
  · exact ((frobenius_pair S N hN hno u hu).1 (h.1.symm.trans hτu)).elim

include hN hno hu in
theorem ratio_mul_of_ne (τ : K ≃ₐ[k] K) (hne : τ u ≠ u) (hz' : z^2 * u = τ u) :
    τ z * z = -1 := by
  rcases ratio_action S N hN hno u hu (τ u) (map_root S N u hu τ) z hz' τ with h | h
  · exact (hne h.1).elim
  · rw [h.2.2]
    exact frobenius_ratio_mul S N hN hno u hu z (hz'.trans h.1)

end GL3LLC.BoundaryOcticRatios
