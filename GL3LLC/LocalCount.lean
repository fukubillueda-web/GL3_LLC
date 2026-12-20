import GL3LLC.LocalPairEquiv
import GL3LLC.ManuscriptAlignment

/-!
# The local numerical input for the mixed characteristic case

Koch's theorem is stated on the finite-image, general-position set.
We identify this set with all the normalized classes at the Swan
conductors used in the construction. No Jacquet–Langlands comparison
or division-algebra cardinality is used here.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.LocalCount

open LocalWeil

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def GeneralPosition (r : WeilClass F) : Prop :=
  ∀ ν : ContinuousQuasiChar F, r.swan ≤ (r.twist ν).swan

def KochSet (π : Fˣ) (m : ℕ) :=
  {r : NormalizedWeil π m // r.val.FiniteImage ∧ GeneralPosition r.val}

variable [CharP (ResidueField F) 3]

theorem general_position (r : WeilClass F) (hp : ¬ 3 ∣ r.swan) : GeneralPosition r := by
  obtain ⟨ψ,_⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  rw [R.swan_cls ψ] at hp
  intro ν
  rw [← Weil.cls_twist, Weil.swan_cls _ ψ, Weil.swan_cls _ ψ]
  exact le_trans (le_max_left _ _)
    (prime_twist_swan F (ringChar.eq _ 3) _ R.sm R.irr R.dim hp ν).symm.le

def normalized (π : Fˣ) (hπ : ord F (π : F) = 1) (m : ℕ) (hp : ¬ 3 ∣ m) :
    KochSet π m ≃ NormalizedWeil π m :=
  Equiv.subtypeUnivEquiv fun r =>
    ⟨r.finite_image hπ, general_position r.val (by rwa [r.property.1])⟩

/-- H. Koch, On the local Langlands conjecture for central division
algebras of index p, §5, Theorem 5.9, p. 267, with p = 3.
Only the Galois count of §4 and §5 is used. -/
axiom koch_general_position [CharZero F] (π : Fˣ) (hπ : ord F (π : F) = 1)
    (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m) :
    Nat.card (KochSet π m) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1)

theorem mixed [CharZero F] (π : Fˣ) (hπ : ord F (π : F) = 1)
    (m : ℕ) (hp : ¬ 3 ∣ m) :
    Nat.card (NormalizedWeil π m) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  have hm := Nat.pos_of_ne_zero (show m ≠ 0 from fun e => hp (e ▸ dvd_zero 3))
  exact (Nat.card_congr (normalized π hπ m hp).symm).trans
    (koch_general_position π hπ m hm hp)

theorem count (π : Fˣ) (hπ : ord F (π : F) = 1) (m : ℕ) (hp : ¬ 3 ∣ m) :
    Nat.card (NormalizedAuto π m) = Nat.card (NormalizedWeil π m) ∧
    Finite (NormalizedWeil π m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun e => hp (e ▸ dvd_zero 3))
  have hw : Nat.card (NormalizedWeil π m) =
      3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
    rcases CharP.char_is_prime_or_zero F (ringChar F) with h|h
    · have hz : (ringChar F : ringOfIntegers F) = 0 := by
        apply Subtype.ext
        simp
      have hr := congrArg (residueMap F) hz
      rw [map_natCast, map_zero] at hr
      have hd := (CharP.cast_eq_zero_iff (ResidueField F) 3 _).mp hr
      have he := ((Nat.dvd_prime h).mp hd).resolve_left (by decide)
      haveI : CharP F 3 := he.symm ▸ (inferInstance : CharP F (ringChar F))
      exact Fourier.fourier_normalized_count m hp π hπ
    · haveI : CharP F 0 := h ▸ (inferInstance : CharP F (ringChar F))
      haveI : CharZero F := CharP.charP_to_charZero F
      exact mixed π hπ m hp
  refine ⟨(IwahoriNormalizer.Manuscript.automorphic_normalized_count π hπ m hm hp).trans
    hw.symm, ?_⟩
  apply Nat.finite_of_card_ne_zero
  rw [hw]
  have hq := one_lt_residueCard F
  have hq' : 0 < residueCard F - 1 := by omega
  have hq'' : 0 < residueCard F := by omega
  positivity

end GL3LLC.RankThree.LocalCount
