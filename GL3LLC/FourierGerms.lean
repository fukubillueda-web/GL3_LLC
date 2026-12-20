import GL3LLC.FourierSecondSpecialization
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Local Weil classes and lisse families on the relative torus

Use the actual arithmetic fundamental group of Spec k[x,t,t⁻¹].
A coefficient comparison gives the 2-adic topology on the matrix
entries. An unrestricted constant Frobenius scalar is kept separate.
An expansion of a germ in the Grothendieck group is specified by
the trace on every element of the local Weil group.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

open FiniteGaloisRepresentations CubicResidueData

structure Piece (K : Type) [Field K] [Finite K] where
  V : FDRep ℂ (W K⸨X⸩)
  sm : smooth K⸨X⸩ V
  irr : Irreducible K⸨X⸩ V

variable {k K : Type} [Field k] [Field K] [Finite K]

namespace Piece

def rank (v : Piece K) := Module.finrank ℂ v.V
def ram (v : Piece K) := swan K⸨X⸩ v.V
def tr (g : W K⸨X⸩) (v : Piece K) := LinearMap.trace ℂ _ (v.V.ρ g)
def det (g : W K⸨X⸩) (v : Piece K) := determinantCharacter v.V g

def line (χ : ContinuousQuasiChar K⸨X⸩) : Piece K :=
  let d := canonicalLocalQuasiCharData _ χ
  ⟨lineRep (lift K⸨X⸩ χ), smooth_line _ d,irreducible_line _ d⟩

theorem rank_line (χ : ContinuousQuasiChar K⸨X⸩) : (line χ).rank = 1 :=
  lineRep_finrank _

theorem ram_line (χ : ContinuousQuasiChar K⸨X⸩) : (line χ).ram = sw χ :=
  line_swan _ (canonicalLocalQuasiCharData _ χ)

def tensor (χ : ContinuousQuasiChar K⸨X⸩) (v : Piece K) : Piece K :=
  ⟨twist v.V (lift _ χ),smooth_twist _ _ _ v.sm,CubicWeil.irreducible_twist _ _ _ v.irr⟩

theorem rank_tensor (χ : ContinuousQuasiChar K⸨X⸩) (v : Piece K) :
    (tensor χ v).rank = v.rank := rfl

theorem ram_tensor_tame (χ : ContinuousQuasiChar K⸨X⸩) (v : Piece K) (hv : v.ram = 0) :
    (tensor χ v).ram = v.rank * sw χ := by
  let d := canonicalLocalQuasiCharData _ χ
  by_cases h : v.ram = v.rank * sw χ
  · have hle : (tensor χ v).ram ≤ max v.ram (v.rank * sw χ) := upper_twist_bound _ _ v.sm v.irr d
    omega
  · have he : (tensor χ v).ram = max v.ram (v.rank * sw χ) :=
      distinct_break_twist _ _ v.sm v.irr d h
    rw [he,hv,zero_max]

theorem ram_tensor_high (χ : ContinuousQuasiChar K⸨X⸩) (v : Piece K) (hv : v.rank < v.ram)
    (hc : sw χ ≤ 1) : (tensor χ v).ram = v.ram := by
  have h : v.rank * sw χ < v.ram :=
    (Nat.mul_le_mul_left v.rank hc).trans_lt (by rwa [mul_one])
  exact (distinct_break_twist _ _ v.sm v.irr (canonicalLocalQuasiCharData _ χ) h.ne').trans
    (max_eq_left h.le)

variable [CharP K 3]

def ft (o : Source) (v : Piece K) (h : o.allowed v.rank v.ram) : Piece K :=
  let P := transform_simple K standardPsi0 standard_ne_one o v.V v.sm v.irr h
  ⟨transform K standardPsi0 o v.V v.sm v.irr,P.1,P.2.1⟩

theorem ft_spec (o : Source) (v : Piece K) (h : o.allowed v.rank v.ram) :
    (ft o v h).rank = o.rank v.rank v.ram ∧ (ft o v h).ram = v.ram :=
  (transform_simple K standardPsi0 standard_ne_one o v.V v.sm v.irr h).2.2

def fromZero (v : Piece K) := ft .zero v (by simp [Source.allowed])

theorem fromZero_spec (v : Piece K) :
    v.fromZero.rank = v.rank + v.ram ∧ v.fromZero.ram = v.ram :=
  ft_spec .zero _ _

theorem fromZero_det (v : Piece K) (u : K⸨X⸩ˣ) (g : W K⸨X⸩) (hg : recMap K⸨X⸩ g = u) :
    det g v.fromZero = zeroDet v.V v.sm v.irr u := by
  change determinantCharacter (transform K standardPsi0 .zero v.V v.sm v.irr) g = _
  rw [zeroDet_spec,lift_apply,hg]

end Piece

abbrev Germ (K : Type) [Field K] [Finite K] := List (Piece K)

namespace Germ

def rank (L : Germ K) := (L.map Piece.rank).sum
def ram (L : Germ K) := (L.map Piece.ram).sum
def tr (L : Germ K) (g : W K⸨X⸩) := (L.map (Piece.tr g)).sum
def det (L : Germ K) (g : W K⸨X⸩) := (L.map (Piece.det g)).prod

@[simp] theorem rank_cons (v : Piece K) (L : Germ K) : rank (v::L) = v.rank + rank L := by
  simp [rank]

@[simp] theorem ram_cons (v : Piece K) (L : Germ K) : ram (v::L) = v.ram + ram L := by
  simp [ram]

theorem rank_tensor (L : Germ K) (χ : ContinuousQuasiChar K⸨X⸩) :
    rank (L.map (Piece.tensor χ)) = rank L := by
  induction L <;> simp_all [Piece.rank_tensor]

theorem ram_tensor_tame (L : Germ K) (hL : ram L = 0) (χ : ContinuousQuasiChar K⸨X⸩) :
    ram (L.map (Piece.tensor χ)) = rank L * sw χ := by
  induction L with
  | nil => simp [ram,rank]
  | cons v L ih =>
    obtain ⟨hv,hL⟩ := Nat.add_eq_zero_iff.mp ((ram_cons v L).symm.trans hL)
    rw [List.map_cons,ram_cons,Piece.ram_tensor_tame _ _ hv,ih hL,rank_cons,add_mul]

variable [CharP K 3]

theorem zero_spec (L : Germ K) :
    rank (L.map Piece.fromZero) = rank L + ram L ∧ ram (L.map Piece.fromZero) = ram L := by
  induction L with
  | nil => simp [rank,ram]
  | cons v L ih =>
    obtain ⟨h,h'⟩ := v.fromZero_spec
    rw [List.map_cons,rank_cons,ram_cons,rank_cons,ram_cons,ih.1,ih.2,h,h']
    exact ⟨by ac_rfl,rfl⟩

def symbol (L : Germ K) := det (L.map Piece.fromZero) (atParameter K)

theorem symbol_cons (v : Piece K) (L : Germ K) :
    symbol (v::L) = zeroDet v.V v.sm v.irr (parameterUnit K) * symbol L := by
  simp only [symbol,det,List.map_cons,List.prod_cons,
    Piece.fromZero_det v _ _ (atParameter_rec K)]

end Germ

abbrev Family (k : Type) [Field k] :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3], (k[X] →+* K) → Germ K

abbrev Torus (k : Type) [Field k] := LaurentPolynomial k[X]

def puncture (y : k[X] →+* K) (o : Source) : Torus k →+* K⸨X⸩ :=
  LaurentPolynomial.eval₂ ((HahnSeries.C : K →+* K⸨X⸩).comp y)
    (match o with | .zero => parameterUnit K | .infinity => (parameterUnit K)⁻¹)

/-- A local system defined over a finite extension of ℚ₂, tensored
with a constant Weil line of geometric Frobenius value α. -/
structure Sheaf (ι : ℂ ≃+* PadicAlgCl 2) (k : Type) [Field k] where
  n : ℕ
  α : ℂˣ
  ρ : Loop (genericPoint (Torus k)) →* Matrix (Fin n) (Fin n) ℂ
  continuous : ∀ i j, Continuous (fun g => ι (ρ g i j))
  rational : ∃ L : IntermediateField ℚ_[2] (PadicAlgCl 2),
    FiniteDimensional ℚ_[2] L ∧ ∀ g i j, ι (ρ g i j) ∈ L

variable {ι : ℂ ≃+* PadicAlgCl 2}

def atGerm (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) :=
  Loop.transport (path_exists (genericPoint (Torus k)) (geometricPoint (puncture y o))).some
    (galoisLoop (puncture y o) g.val)

def Sheaf.expand (H : Sheaf ι k) (o : Source) (A : Family k) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
    Germ.tr (A K y) g = (((H.α ^ LaurentConstants.constDegree (y.comp Polynomial.C)) ^
      unitOrder K⸨X⸩ (recMap K⸨X⸩ g) : ℂˣ) : ℂ) * Matrix.trace (H.ρ (atGerm o y g))

def Realized (ι : ℂ ≃+* PadicAlgCl 2) (o : Source) (A : Family k) : Prop :=
  ∃ H : Sheaf ι k, H.expand o A

def Both (ι : ℂ ≃+* PadicAlgCl 2) (A B : Family k) : Prop :=
  ∃ H : Sheaf ι k, H.expand .zero A ∧ H.expand .infinity B

end
end GL3LLC.Fourier.Geometry
