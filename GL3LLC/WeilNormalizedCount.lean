import GL3LLC.IwahoriBijection
import GL3LLC.CloseRestriction
import GL3LLC.CloseCounts
import GL3LLC.NormalizedWeilOrbits

/-!
# Normalized Weil count and the number of unramified orbits

Over characteristic zero the normalized numerical comparison and the
regular block calculation determine the cardinality. In characteristic
three the Weil family alone can be transferred to a characteristic-zero
field with the same residue size. No transfer of automorphic factors
or correspondence theorem is needed for this count.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open IwahoriNormalizer CloseFields

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  (π : Fˣ) (hπ : ord F (π:F) = 1) (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)

include hπ hm hp

theorem mixed_normalizedWeil_count [CharZero F] :
    Nat.card (NormalizedWeil π m) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) :=
  (mixed_finite_counts π hπ m hm).1.symm.trans (automorphic_normalized_count π hπ m hm hp)

omit [CharP (ResidueField F) 3] in
theorem equal_normalizedWeil_count [CharP F 3] :
    Nat.card (NormalizedWeil π m) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  obtain ⟨K,_,_,_,_,_,_,C,rfl⟩ := exists_pointed_approximation π hπ (m+1) (by omega)
  obtain ⟨e⟩ := C.normalizedWeil m (by omega)
  rw [Nat.card_congr e,mixed_normalizedWeil_count C.rightUnit C.ord_rightUnit m hm hp,
    C.residueCard_eq (by omega)]

theorem weil_normalized_count :
    Nat.card (NormalizedWeil π m) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  by_cases hc : ringChar F = 0
  · haveI : CharP F 0 := hc ▸ (inferInstance : CharP F (ringChar F))
    haveI : CharZero F := CharP.charP_to_charZero F
    exact mixed_normalizedWeil_count π hπ m hm hp
  have hpos := (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hc
  have hzero : (ringChar F : ringOfIntegers F) = 0 := by
    apply Subtype.ext
    simp
  have hres := congrArg (residueMap F) hzero
  rw [map_natCast,map_zero] at hres
  have h3 := (CharP.cast_eq_zero_iff (ResidueField F) 3 _).mp hres
  have he := ((Nat.dvd_prime hpos).mp h3).resolve_left (by decide)
  haveI : CharP F 3 := he.symm ▸ (inferInstance : CharP F (ringChar F))
  exact equal_normalizedWeil_count π hπ m hm hp

omit hπ in
theorem weil_orbit_count :
    Nat.card (WeilTwistOrbits F m) = (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let u := Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx]))
  have he := weil_normalized_count u hx m hm hp
  rw [normalizedWeil_card_orbits u hx m hp,mul_assoc] at he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he

end GL3LLC.RankThree
