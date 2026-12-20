import GL3LLC.FourierTorusLine
import GL3LLC.FourierMonomialGerms
import GL3LLC.FourierGaussianExtension

/-!
# Relative Fourier transformation on the torus

The cohomological inputs are the constant-conductor criterion on
the compactified relative curve, proper base change, and Laumon's
fiberwise stationary phase. The source is extended by zero. The
output coordinate is the reciprocal of the dual coordinate.

The criterion below is applied only over the torus in the dual
coordinate. Unramifiedness at the dual origin is treated separately
using the local slopes at the source infinity.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

open CubicResidueData

variable [Finite k] [CharP k 3] [CharP K 3]

/-- Trace of the whole local action, with its constant twist. -/
def Sheaf.trace (H : Sheaf ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) : ℂ :=
  (((H.α ^ LaurentConstants.constDegree (y.comp Polynomial.C)) ^
    unitOrder K⸨X⸩ (recMap K⸨X⸩ g) : ℂˣ) : ℂ) * Matrix.trace (H.ρ (atGerm o y g))

omit [Finite k] [CharP k 3] [CharP K 3] in
theorem Germ.tr_one (L : Germ K) : tr L 1 = (rank L : ℂ) := by
  induction L with
  | nil => simp [tr,rank]
  | cons v L h =>
    have ht : Piece.tr 1 v = (v.rank : ℂ) := by
      rw [Piece.tr,map_one,LinearMap.trace_one]
      rfl
    simp only [tr,List.map_cons,List.sum_cons,ht,rank_cons,Nat.cast_add] at h ⊢
    rw [h]

omit [Finite k] [CharP k 3] in
theorem Sheaf.expand_rank (H : Sheaf ι k) {o : Source} {A : Family k}
    (h : H.expand o A) (y : k[X] →+* K) : Germ.rank (A K y) = H.n := by
  have he := h K y 1
  have ho : unitOrder K⸨X⸩ 1 = 0 := by
    apply WithTop.coe_eq_coe.mp
    rw [← ord_coe_eq_unitOrder,Units.val_one,ord_one,WithTop.coe_zero]
  have h1 : atGerm o y 1 = 1 := by
    unfold atGerm
    change Loop.transport _ (galoisLoop _ 1) = _
    rw [map_one,map_one]
  rw [Germ.tr_one,h1,map_one,map_one,ho,zpow_zero,Units.val_one,one_mul,
    Matrix.trace_one,Fintype.card_fin] at he
  exact_mod_cast he

/-- Kernel on the source infinity trait at a nonzero dual point. -/
def kernel (s : Kˣ) := asChar K (HahnSeries.single (-1) (s : K))

theorem kernel_sw (s : Kˣ) : sw (kernel s) = 1 := by
  unfold sw kernel
  rw [asChar_conductor_eq K _ 1 (by decide) (by decide) (by
    rw [ord_laurent (HahnSeries.single_ne_zero s.ne_zero),HahnSeries.order_single s.ne_zero]
    rfl)]

def Piece.atInfinity (v : Piece K) : Option (Piece K) :=
  if h : v.rank < v.ram then some (v.ft .infinity (fun _ => h)) else none

def stationaryGerm (A B : Germ K) : Germ K :=
  B.filterMap Piece.atInfinity ++ A.map Piece.fromZero

/-- Both terms in the conductor of the integrand extended by zero. -/
def conductor (A B : Germ K) (s : Kˣ) : ℕ :=
  (Germ.rank A + Germ.ram A) +
    (Germ.rank B + Germ.ram (B.map (Piece.tensor (kernel s))))

namespace Classical

/-- The fixed comparison for the auxiliary prime 2 throughout the
vanishing-cycle and Fourier constructions. Laumon (1987), (4.1.1). -/
axiom coeff : ℂ ≃+* PadicAlgCl 2

/-- Geometric generic stalk of R¹p! with kernel ψ(b/t), on the
specified trait of the target torus. Laumon §§1.2, 2.3. -/
axiom compact {k K : Type} [Field k] [Finite k] [CharP k 3] [Field K] [Finite K] [CharP K 3]
    (H : Sheaf coeff k) (o : Source) (y : k[X] →+* K) :
  FDRep ℂ (W K⸨X⸩)

/-- Deligne–Laumon 1981, 2.1.1 and 2.1.2 and proper base change.
Here the base is A¹ × Gm, the compactification P¹ and the boundary
the two disjoint sections. The conductor is constructible, so it
suffices to test it at points with finite residue field. -/
axiom compact_lisse {k : Type} [Field k] [Finite k] [CharP k 3]
    (H : Sheaf coeff k) (A B : Family k)
    (h₀ : H.expand .zero A) (hi : H.expand .infinity B)
    (d : ℕ) (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K)
      (s : Kˣ), conductor (A K y) (B K y) s = d) :
    ∃ J : Sheaf coeff k,
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K)
        (o : Source) (g : W K⸨X⸩),
        J.trace o y g = LinearMap.trace ℂ _ ((compact H o y).ρ g)

/-- Laumon 2.3.3.1(iii), 2.4.2.2–3 and 2.4.3(i),(iii), in the
Grothendieck group. Only the two rational punctures occur. -/
axiom stationary (H : Sheaf coeff k) (y : k[X] →+* K) (A B : Germ K)
    (h₀ : ∀ g, Germ.tr A g = H.trace .zero y g)
    (hi : ∀ g, Germ.tr B g = H.trace .infinity y g) (g : W K⸨X⸩) :
    LinearMap.trace ℂ _ ((compact H .zero y).ρ g) = Germ.tr (stationaryGerm A B) g

/-- Laumon 2.3.1.3(ii). When every slope at infinity exceeds
one the dual origin is lisse. Its semisimplification is unramified. -/
axiom regular_origin (H : Sheaf coeff k) (y : k[X] →+* K) (B : Germ K)
    (hi : ∀ g, Germ.tr B g = H.trace .infinity y g)
    (h : ∀ b ∈ B, b.rank < b.ram) :
    ∃ L : Germ K, Germ.ram L = 0 ∧
      ∀ g, LinearMap.trace ℂ _ ((compact H .infinity y).ρ g) = Germ.tr L g

end Classical

open Classical

theorem compact_family (A B : Family k) (hAB : Both coeff A B)
    (d : ℕ) (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K)
      (s : Kˣ), conductor (A K y) (B K y) s = d) :
    ∃ J : Sheaf coeff k,
      J.expand .zero (fun K _ _ _ y => stationaryGerm (A K y) (B K y)) ∧
      ((∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
          ∀ b ∈ B K y, b.rank < b.ram) →
        ∃ C : Family k, J.expand .infinity C ∧
          ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K), Germ.ram (C K y) = 0) := by
  obtain ⟨H,h₀,hi⟩ := hAB
  obtain ⟨J,hJ⟩ := compact_lisse H A B h₀ hi d h
  refine ⟨J,?_,?_⟩
  · intro K _ _ _ y g
    exact ((hJ K y .zero g).trans
      (stationary H y _ _ (h₀ K y) (hi K y) g)).symm
  intro hh
  have hC (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :=
    regular_origin H y _ (hi K y) (hh K y)
  choose C hC₁ hC₂ using hC
  exact ⟨C,fun K _ _ _ y g => ((hJ K y .infinity g).trans (hC₂ K y g)).symm,hC₁⟩

end
end GL3LLC.Fourier.Geometry
