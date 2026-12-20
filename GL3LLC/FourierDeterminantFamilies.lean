import GL3LLC.FourierSecondFamily
import GL3LLC.FourierTameSection

/-!
# Determinant families on the punctured relative line

The fixed summands are subtracted on the level of actual continuous
rank-one representations of the torus. Their values at every finite
point are computed by restriction, using traces of powers to pass
from an equality of classes to the determinant. This gives both
lines of the Fourier determinant families proposition.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

open CubicResidueData Classical
variable [Finite k] [CharP k 3] [CharP K 3]

omit [CharP K 3] in
theorem Germ.det_cons (v : Piece K) (L : Germ K) (g : W K⸨X⸩) :
    det (v :: L) g = Piece.det g v * det L g := by
  simp [det]

omit [CharP K 3] in
theorem Germ.det_character (L : Germ K) :
    ∃ χ : ContinuousQuasiChar K⸨X⸩, ∀ g, det L g = χ (recMap K⸨X⸩ g) := by
  induction L with
  | nil => exact ⟨1,fun g => rfl⟩
  | cons v L ih =>
    obtain ⟨χ,hχ⟩ := determinant_lift _ v.V v.sm
    obtain ⟨τ,hτ⟩ := ih
    refine ⟨χ * τ,fun g => ?_⟩
    rw [det_cons,Piece.det,hχ,lift_apply,hτ]
    rfl

open LaurentConstants

theorem Compatible.det {T : Fixed k} (h : Compatible T) (f : k →+* K) (g : W K⸨X⸩) :
    Germ.det (T K f) g =
      Germ.det (T k (RingHom.id k)) (inclusion k⸨X⸩ (Extension f) g) := by
  apply Germ.det_eq_of_powers
  intro n
  exact (h K f (g^n)).trans (congrArg (Germ.tr _) (map_pow (inclusion k⸨X⸩ (Extension f))
    (show W (Extension f) from g) n))

theorem Compatible.line {T : Fixed k} (h : Compatible T) :
    ∃ L : Line k, ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K)
      (g : W K⸨X⸩), L.value .zero y g = Germ.det (spread T K y) g := by
  obtain ⟨χ,hχ⟩ := Germ.det_character (T k (RingHom.id k))
  obtain ⟨L,_,_,hL,_⟩ := extension_line .zero χ
  refine ⟨L,?_⟩
  intro K _ _ _ y g
  rw [hL K y g,spread,h.det,hχ,recMap_inclusion]
  rfl

/-- Remove a fixed packet from the local expansion of a lisse
family, preserving the full character on the punctured trait. -/
theorem remove_fixed (T : Fixed k) (ht : Compatible T) (H : Sheaf ι k)
    (P : ∀ (K : Type) [Field K] [Finite K] [CharP K 3], (k[X] →+* K) → Piece K)
    (h : H.expand .zero (fun K _ _ _ y => P K y :: spread T K y))
    (f : Fourier.Family k)
    (hf : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
      Piece.det g (P K y) = f K y (recMap K⸨X⸩ g)) :
    ∃ L : DetLine ι k, L.realizes .zero f := by
  obtain ⟨M,hM⟩ := ht.line
  refine ⟨H.determinant.mul (DetLine.ofLine ι M).inv,?_⟩
  intro K _ _ _ y g
  rw [DetLine.mul_value,DetLine.inv_value,DetLine.ofLine_value,← H.expand_det h y g,
    Germ.det_cons,hM K y g,hf K y g,mul_inv_cancel_right]

variable (D : Deformation k) (ν : ContinuousQuasiChar k⸨X⸩)

def secondCharacters : Fourier.Family k :=
  fun _ _ _ _ y => secondLine (D.fiber y) (baseChange (y.comp Polynomial.C) ν)

theorem first_determinant :
    ∃ L : DetLine coeff k, L.realizes .zero D.determinantFamily := by
  obtain ⟨T,_,_,ht,_,H,h,_⟩ := first_family D
  apply remove_fixed T ht H (fun _ _ _ _ y => sigmaPiece D y) h
  intro K _ _ _ y g
  change determinantCharacter (D.fiber y).rep g = _
  rw [(D.fiber y).det_spec,lift_apply]
  rfl

theorem second_determinant :
    ∃ L : DetLine coeff k, L.realizes .zero (secondCharacters D ν) := by
  obtain ⟨T,J,_,ht,_,h,_⟩ := second_family D ν
  apply remove_fixed _ (ht.tensor ν).fromZero J
    (fun _ _ _ _ y => (twistedPiece D ν y).fromZero) h
  intro K _ _ _ y g
  exact Piece.fromZero_det _ _ _ rfl

theorem determinant_families :
    ∃ L M : DetLine coeff k, L.realizes .zero D.determinantFamily ∧
      M.realizes .zero (secondCharacters D ν) ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        (sigmaPiece D y).rank = 3 ∧ (sigmaPiece D y).ram = D.m ∧
        (twistedPiece D ν y).ram = D.S ν ∧
        (twistedPiece D ν y).fromZero.rank = 3 + D.S ν ∧
        sw (D.determinantFamily K y) ≤ D.m / 3 ∧
        QuasiCharTrivialOnUnitFiltration K⸨X⸩ (secondCharacters D ν K y) 1 := by
  obtain ⟨L,hL⟩ := first_determinant D
  obtain ⟨M,hM⟩ := second_determinant D ν
  refine ⟨L,M,hL,hM,?_⟩
  intro K _ _ _ y
  refine ⟨sigma_rank D y,sigma_ram D y,twisted_ram D ν y,(twisted_transform D ν y).1,
    ?_,secondLine_tame _ _⟩
  change sw (D.fiber y).det ≤ _
  have h := (D.weil_value ν y).1
  omega

theorem second_symbol_line (n : ℕ) :
    WeilLine (k := k) (fun K _ _ _ y => reduce coeff n (D.secondValue ν K y)) := by
  obtain ⟨M,hM⟩ := second_determinant D ν
  exact M.symbol _ hM (fun _ _ _ _ _ => secondLine_tame _ _) n

end
end GL3LLC.Fourier.Geometry
