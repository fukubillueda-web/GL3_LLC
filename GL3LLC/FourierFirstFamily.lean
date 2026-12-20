import GL3LLC.FourierGermRestriction

/-!
# First relative Fourier family

The integrand has the same total dimension at every finite point.
Stationary phase at the dual infinity separates a fixed tame packet
and the high-slope transform. At the dual origin there is only tame
monodromy. Remove the constant Gaussian on the entire family.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

open CubicResidueData Classical
variable [Finite k] [CharP k 3] [CharP K 3]

def qInv (K : Type) [Field K] [Finite K] [CharP K 3] := (inverse_Q K).choose

theorem gaussian_line (o : Source) :
    (Line.constant (k := k) (Units.mk0 (gaussian k) (gaussian_ne_zero k))⁻¹).realizes o
      (fun K _ _ _ _ => qInv K) := by
  intro K _ _ _ y g
  change ((_⁻¹ ^ _) ^ _ * (1:ℂˣ)) = lift K⸨X⸩ (inverse_Q K).choose g
  rw [mul_one,(inverse_Q K).choose_spec.1,MonoidHom.inv_apply,
    Q_degree (y.comp Polynomial.C),inv_pow,inv_zpow]

variable (D : Deformation k) (y : k[X] →+* K)

def sigmaPiece : Piece K :=
  ⟨(D.fiber y).rep,(D.fiber y).sm,(D.fiber y).irr⟩

theorem sigma_rank : (sigmaPiece D y).rank = 3 := (D.fiber y).dim

theorem sigma_ram : (sigmaPiece D y).ram = D.m :=
  (basic_properties _ D.hp _ _ (D.sw_inducing y)).2.2.2.1

theorem source_high : (sourcePiece D y).rank < (sourcePiece D y).ram := by
  rw [(source_spec D y).1,(source_spec D y).2]
  have := D.hpos
  unfold r
  omega

omit [CharP K 3] in
private theorem piece_eq {p q : Piece K} (h : p.V = q.V) : p = q := by
  cases p
  cases q
  congr

theorem normalized_source :
    Piece.tensor (qInv K) ((sourcePiece D y).ft .infinity (fun _ => source_high D y)) =
      sigmaPiece D y := by
  apply piece_eq
  dsimp only [Piece.tensor,Piece.ft,qInv,sigmaPiece,Deformation.fiber,parameter,sigma,raw]
  rw [(inverse_Q K).choose_spec.1,source,if_neg (not_lt_of_ge D.hpos.le)]
  rfl

def fixedFirst (T : Fixed k) : Fixed k :=
  fun K _ _ _ f => ((T K f).map Piece.fromZero).map (Piece.tensor (qInv K))

theorem first_conductor (L : Germ K) (hr : Germ.rank L = r D.m) (hw : Germ.ram L = 0)
    (s : Kˣ) : conductor L [sourcePiece D y] s = r D.m + (r D.m + D.m) := by
  rw [conductor,hr,hw,add_zero,Germ.rank_cons,(source_spec D y).1,List.map_cons,
    List.map_nil,Germ.ram_cons,Piece.ram_tensor_high _ _ (source_high D y) (kernel_sw s).le,
    (source_spec D y).2]
  simp [Germ.rank,Germ.ram]

theorem first_stationary (T : Fixed k) :
    (stationaryGerm (spread T K y) [sourcePiece D y]).map (Piece.tensor (qInv K)) =
      sigmaPiece D y :: spread (fixedFirst T) K y := by
  simp only [stationaryGerm,List.filterMap_cons, Piece.atInfinity, dif_pos (source_high D y),
    List.filterMap_nil,List.cons_append,List.nil_append,List.map_cons,normalized_source]
  rfl

def firstZero (T : Fixed k) : Family k :=
  fun K _ _ _ y => sigmaPiece D y :: spread T K y

def TameFixed (T : Fixed k) (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (f : k →+* K),
    Germ.rank (T K f) = n ∧ Germ.ram (T K f) = 0

def Tame (B : Family k) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K), Germ.ram (B K y) = 0

/-- Commutation of local Fourier transform from zero with constant
extension. Takeuchi, IMRN 2023, Prop. 3.4(2), p. 14642, with (1), (4)
for coefficients and Tor amplitude. Traces specify the semisimplification on each
side. The unramified scalar passes through by projection. -/
axiom Classical.restrict_zero {k K : Type} [Field k] [Field K] [Finite k] [Finite K]
    [CharP k 3] [CharP K 3] (f : k →+* K) (A : Germ k) (B : Germ K)
    (h : ∀ g, Germ.tr B g =
      Germ.tr A (inclusion k⸨X⸩ (LaurentConstants.Extension f) g)) (g : W K⸨X⸩) :
    Germ.tr (B.map Piece.fromZero) g =
      Germ.tr (A.map Piece.fromZero) (inclusion k⸨X⸩ (LaurentConstants.Extension f) g)

theorem Compatible.fromZero {T : Fixed k} (h : Compatible T) :
    Compatible (fun K _ _ _ f => (T K f).map Piece.fromZero) :=
  fun K _ _ _ f => Classical.restrict_zero f _ _ (h K f)

theorem first_family :
    ∃ (T : Fixed k) (B : Family k),
      TameFixed T (r D.m) ∧ Compatible T ∧ Tame B ∧ Both coeff (firstZero D T) B := by
  obtain ⟨T,hT,hAB⟩ := source_family D
  have ht : Compatible T := by
    obtain ⟨H,h₀,_⟩ := hAB
    exact compatible_spread T (ι := coeff) ⟨H,h₀⟩
  obtain ⟨H,h₀,hi⟩ := compact_family _ _ hAB (r D.m + (r D.m + D.m)) (by
    intro K _ _ _ y s
    obtain ⟨ht,hw⟩ := hT K (y.comp Polynomial.C)
    exact first_conductor D y _ ht hw s)
  obtain ⟨C,hC,hc⟩ := hi (by
    intro K _ _ _ y b hb
    obtain rfl := List.mem_singleton.mp hb
    exact source_high D y)
  refine ⟨fixedFirst T,twistFamily C (fun K _ _ _ _ => qInv K),?_,ht.fromZero.gaussian,?_,
    H.tensor _,?_,H.expand_tensor _ hC (gaussian_line _)⟩
  · intro K _ _ _ f
    obtain ⟨ht,hw⟩ := hT K f
    obtain ⟨ht',hw'⟩ := Germ.zero_spec (T K f)
    rw [ht,hw,add_zero] at ht'
    rw [hw] at hw'
    rw [fixedFirst,Germ.rank_tensor,Germ.ram_tensor_tame _ hw',ht']
    simp only [qInv,(inverse_Q K).choose_spec.2,mul_zero,and_self]
  · intro K _ _ _ y
    rw [twistFamily,Germ.ram_tensor_tame _ (hc K y),qInv,(inverse_Q K).choose_spec.2,mul_zero]
  · intro K _ _ _ y g
    have he := H.expand_tensor _ h₀ (gaussian_line .zero) K y g
    rw [twistFamily,first_stationary] at he
    exact he

end
end GL3LLC.Fourier.Geometry
