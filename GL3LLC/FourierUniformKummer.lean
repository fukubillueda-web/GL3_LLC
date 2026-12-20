import GL3LLC.FourierSymbol
import GL3LLC.FourierGerms
import GL3LLC.AffineFiniteImage

/-!
# A common Kummer degree for the tame local restrictions

The global character has finite image. On geometric unit groups the
values also have order dividing the size of the residue unit group,
so the three-primary part of the global exponent is unnecessary.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry

open AffineEtale LocalWeil

variable {k : Type} [Field k] {B : Type*} [CommGroup B] [TopologicalSpace B]
  [DiscreteTopology B]

private theorem atGerm_pow {K : Type} [Field K] [Finite K] (o : Source)
    (y : k[X] →+* K) (g : W K⸨X⸩) (n : ℕ) :
    atGerm o y (g ^ n) = atGerm o y g ^ n := by
  rw [atGerm, atGerm, Subgroup.coe_pow, map_pow, map_pow]

/-- A single even cover of degree prime to three kills the tame unit
part at all finite points, over every finite extension of constants. -/
theorem uniform_kummer (χ : Character (genericPoint (Torus k)) B)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
      recMap K⸨X⸩ g ∈ unitFiltration K⸨X⸩ 1 → χ.val (atGerm .zero y g) = 1) :
    ∃ n : ℕ, 0 < n ∧ Even n ∧ ¬ 3 ∣ n ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
        recMap K⸨X⸩ g ∈ unitGroup K⸨X⸩ → χ.val (atGerm .zero y g) ^ n = 1 := by
  haveI : Finite χ.val.range := χ.finite_range.to_subtype
  obtain ⟨e,d,hd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := χ.val.range)).ne' 3 (by decide)
  refine ⟨d*2, by omega, ⟨d,by omega⟩, by omega, ?_⟩
  intro K _ _ _ y g hg
  let F := K⸨X⸩
  let v : unitFiltration F 0 := ⟨recMap _ g,hg⟩
  have hh := pow_card_eq_one' (x := unitFiltrationQuotientMk F (Nat.zero_le 1) v)
  rw [unitFiltrationQuotient_card_zero F (show 0 < 1 by decide), Nat.sub_self,
    pow_zero, mul_one, ← map_pow, unitFiltrationQuotientMk_eq_one_iff, Subgroup.coe_pow] at hh
  have hu := h K y (g ^ (residueCard F - 1)) (by rw [map_pow]; exact hh)
  rw [atGerm_pow, map_pow] at hu
  have hq : 3 ∣ residueCard F := by
    letI := residueFieldFintype F
    exact (prime_dvd_char_iff_dvd_card (R := ResidueField F) 3).mp (by rw [ringChar.eq _ 3])
  have hp : (residueCard F - 1).Coprime 3 := by
    have := one_lt_residueCard F
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hc := (Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one hu) hp).pow_right e
  have ha : χ.val (atGerm .zero y g) ^ Nat.card χ.val.range = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := χ.val.rangeRestrict (atGerm .zero y g)))
  rw [he] at ha
  obtain ⟨l,hl⟩ := hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one ha)
  rw [hl,pow_mul,pow_mul,pow_orderOf_eq_one,one_pow,one_pow]

end GL3LLC.Fourier.Geometry
