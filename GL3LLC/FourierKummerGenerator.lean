import GL3LLC.FourierTameSquare

/-!
# Generators of the Laurent source cover

An element of order three generates a totally ramified extension whose
degree is prime to three. Bézout's identity produces a uniformizer inside
the generated subfield. The power equation then gives the minimal
polynomial without a separability assumption on the cubic substitution.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.TamePower

open LaurentEmbedding LaurentEmbedding.Extension

variable {k : Type} [Field k] [Finite k] (a : ℕ) (hp : ¬ 3 ∣ a)
  (U : k⸨X⸩) (hU : 0 < U.order) (hu : U.order = ↑a)
  (V : k⸨X⸩) (hv : V.order = 3)

local notation "F" => k⸨X⸩
local notation "E" => Extension U hU

include hp hu hv

/-- The new cubic parameter generates the entire field over the old
source field, as its order is coprime to the degree of the cover. -/
theorem source_generator :
    IntermediateField.adjoin F ({identify U hU V} : Set E) = ⊤ := by
  have hc : IsCoprime (3 : ℤ) (a : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr hp
  obtain ⟨i,j,hij⟩ := hc
  have hV : V ≠ 0 := parameter_ne_zero V (by omega)
  have h₀ := parameter_ne_zero U hU
  let w := V ^ i * U ^ j
  have hw : ord F w = 1 := by
    unfold w
    rw [WittPolar.ord_laurent (mul_ne_zero (zpow_ne_zero _ hV) (zpow_ne_zero _ h₀)),
      HahnSeries.order_mul (zpow_ne_zero _ hV) (zpow_ne_zero _ h₀),
      order_zpow _ hV, order_zpow _ h₀, hv, hu, mul_comm 3, mul_comm (a:ℤ), hij]
    rfl
  let π : ringOfIntegers E := ⟨identify U hU w, (mem_lattice_zero_iff E).mp (by
    rw [mem_lattice, order_identify, hw]; simp)⟩
  have hπ : (ValuativeRel.valuation E).IsUniformizer (π : E) :=
    (ord_eq_one_iff_isUniformizer E _).mp hw
  have hgen := CubicDifferent.field_adjoin_eq_top_of_integer_adjoin_eq_top F E π
    (algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one F E (Extension.residue U hU) π hπ)
  let L := IntermediateField.adjoin F ({identify U hU V} : Set E)
  have hmem : (π : E) ∈ L := by
    change identify U hU (V ^ i * U ^ j) ∈ L
    rw [map_mul, map_zpow₀, map_zpow₀, ← Extension.parameter]
    have hpow {x : E} (hx : x ∈ L) (n : ℤ) : x ^ n ∈ L := by
      rw [show x ^ n = (L.val (⟨x,hx⟩ ^ n)) by rw [map_zpow₀]; rfl]
      exact (⟨x,hx⟩ ^ n : L).property
    exact mul_mem (hpow (IntermediateField.mem_adjoin_simple_self F _) i)
      (hpow (L.algebraMap_mem _) j)
  have hle : Algebra.adjoin F ({(π : E)} : Set E) ≤ L.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem)
  rw [hgen] at hle
  exact top_unique fun x _ => hle Algebra.mem_top

theorem source_minpoly (T : k⸨X⸩) (h : embed U hU T = V ^ a) :
    minpoly F (identify U hU V) = Polynomial.X ^ a - Polynomial.C T := by
  have hi : IsIntegral F (identify U hU V) := Algebra.IsIntegral.isIntegral _
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
    (Polynomial.monic_X_pow_sub_C _ (by omega))
  · apply minpoly.dvd
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Extension.algebraMap_apply, h, map_pow, sub_self]
  rw [Polynomial.natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hi,
    source_generator a hp U hU hu V hv, IntermediateField.finrank_top',
    Extension.degree, hu, Int.toNat_natCast]

end GL3LLC.Fourier.TamePower
