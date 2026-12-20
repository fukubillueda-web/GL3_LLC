import GL3LLC.FourierFirstFamily

/-!
# The second Fourier family

Twist the normalized first family on the relative torus. Its fixed
tame packet contributes r d to the Swan conductor at zero. At infinity
the second kernel raises every slope to one. The compact transform
therefore has rank m + r d + S and only the origin contributes to
its stationary phase at the output puncture.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

open CubicResidueData Classical
variable [Finite k] [CharP k 3] [CharP K 3]

theorem Germ.no_high (L : Germ K) (h : ram L = 0) :
    L.filterMap Piece.atInfinity = [] := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    obtain ⟨hv,hL⟩ := Nat.add_eq_zero_iff.mp ((ram_cons v L).symm.trans h)
    have hle : ¬ v.rank < v.ram := by omega
    have ha : v.atInfinity = none := dif_neg hle
    rw [List.filterMap_cons,ha,ih hL]

variable (D : Deformation k) (ν : ContinuousQuasiChar k⸨X⸩) (y : k[X] →+* K)

def twistedPiece : Piece K := Piece.tensor (baseChange (y.comp Polynomial.C) ν) (sigmaPiece D y)

theorem twisted_rank : (twistedPiece D ν y).rank = 3 := sigma_rank D y

theorem twisted_ram : (twistedPiece D ν y).ram = D.S ν := D.twisted_swan ν y

theorem twisted_transform :
    (twistedPiece D ν y).fromZero.rank = 3 + D.S ν ∧
    (twistedPiece D ν y).fromZero.ram = D.S ν := by
  rw [← twisted_ram D ν y,← twisted_rank D ν y]
  exact Piece.fromZero_spec _

def twistFixed (T : Fixed k) : Fixed k :=
  fun K _ _ _ f => (T K f).map (Piece.tensor (baseChange f ν))

def secondInput (T : Fixed k) : Family k :=
  fun K _ _ _ y => twistedPiece D ν y :: spread (twistFixed ν T) K y

def secondOutput (T : Fixed k) : Family k :=
  fun K _ _ _ y => (secondInput D ν T K y).map Piece.fromZero

def secondRank := D.m + (D.S ν + r D.m * sw ν)

variable (T : Fixed k) (ht : TameFixed T (r D.m))
include ht in
theorem second_input_spec :
    Germ.rank (secondInput D ν T K y) = D.m ∧
    Germ.ram (secondInput D ν T K y) = D.S ν + r D.m * sw ν := by
  obtain ⟨hr,hw⟩ := ht K (y.comp Polynomial.C)
  rw [secondInput,spread,twistFixed,Germ.rank_cons,Germ.ram_cons,twisted_rank,twisted_ram,
    Germ.rank_tensor,Germ.ram_tensor_tame _ hw,hr,baseChange_sw]
  have h := D.hpos
  unfold r
  exact ⟨by omega,rfl⟩

theorem second_symbol :
    Germ.symbol (secondInput D ν T K y) =
      D.secondValue ν K y * Germ.symbol (spread (twistFixed ν T) K y) := by
  rw [secondInput,Germ.symbol_cons]
  rfl

include ht in
theorem second_output_spec :
    Germ.rank (secondOutput D ν T K y) = secondRank D ν ∧
    Germ.rank ((spread (twistFixed ν T) K y).map Piece.fromZero) = r D.m * (sw ν + 1) := by
  obtain ⟨hr,hw⟩ := ht K (y.comp Polynomial.C)
  obtain ⟨hr',hw'⟩ := second_input_spec D ν y T ht
  rw [secondOutput,(Germ.zero_spec _).1,hr',hw',spread,twistFixed,(Germ.zero_spec _).1,
    Germ.rank_tensor,Germ.ram_tensor_tame _ hw,hr,baseChange_sw,mul_add,mul_one,add_comm (r D.m)]
  exact ⟨rfl,rfl⟩

theorem twisted_family :
    ∃ (T : Fixed k) (C : Family k), TameFixed T (r D.m) ∧ Compatible T ∧ Tame C ∧
      Both coeff (secondInput D ν T) C := by
  obtain ⟨T,B,ht,hr,hb,H,h₀,hi⟩ := first_family D
  obtain ⟨N,τ,hτ,hz,hn⟩ := extension_line .zero ν
  change N.realizes .infinity (constantFamily τ) at hn
  refine ⟨T,twistFamily B (constantFamily τ),ht,hr,?_,H.tensor N,H.expand_tensor N h₀ hz,
    H.expand_tensor N hi hn⟩
  intro K _ _ _ y
  have hw : sw τ = 0 :=
    Nat.sub_eq_zero_of_le (((canonicalLocalQuasiCharData _ τ).trivialOnUnitFiltration_iff 1).mp hτ)
  rw [twistFamily,Germ.ram_tensor_tame _ (hb K y),constantFamily,baseChange_sw,hw,mul_zero]

include ht in
theorem second_conductor (C : Family k) (hc : Tame C)
    (hAC : Both coeff (secondInput D ν T) C) (s : Kˣ) :
    conductor (secondInput D ν T K y) (C K y) s = secondRank D ν + (D.m + D.m) := by
  obtain ⟨H,h₀,hi⟩ := hAC
  obtain ⟨hr,hw⟩ := second_input_spec D ν y T ht
  have hrc := (H.expand_rank hi y).trans ((H.expand_rank h₀ y).symm.trans hr)
  rw [conductor,hr,hw,Germ.ram_tensor_tame _ (hc K y),kernel_sw,mul_one,hrc]
  rfl

theorem second_family :
    ∃ (T : Fixed k) (J : Sheaf coeff k), TameFixed T (r D.m) ∧ Compatible T ∧
      Realized coeff .zero (secondInput D ν T) ∧
      J.expand .zero (secondOutput D ν T) ∧ J.n = secondRank D ν := by
  obtain ⟨T,C,ht,hr,hc,hAC⟩ := twisted_family D ν
  obtain ⟨J,hJ,_⟩ := compact_family _ _ hAC (secondRank D ν + (D.m + D.m))
    (fun _ _ _ _ y => second_conductor D ν y T ht C hc hAC)
  have he : J.expand .zero (secondOutput D ν T) := by
    intro K _ _ _ y g
    have h := hJ K y g
    dsimp only at h
    rw [stationaryGerm,Germ.no_high _ (hc K y),List.nil_append] at h
    exact h
  obtain ⟨H,h₀,_⟩ := hAC
  have y := Deformation.origin k
  exact ⟨T,J,ht,hr,⟨H,h₀⟩,he,(J.expand_rank he y).symm.trans (second_output_spec D ν y T ht).1⟩

end
end GL3LLC.Fourier.Geometry
