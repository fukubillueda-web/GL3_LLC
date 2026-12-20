import GL3LLC.FourierGerms
import GL3LLC.FourierCoefficientReduction
import GL3LLC.FourierTorusLine

/-!
# Constant twists of the local Fourier symbol

For each simple piece the unramified transformation law for the numerical
functional has exponent equal to the rank of the transform from zero.
The signs in the determinant comparison cancel since the Swan conductor
is unchanged. Multiplication over the pieces gives the formula for a germ.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry

open LocalWeil CubicResidueData

variable {K : Type} [Field K] [Finite K]

namespace Piece

private theorem unramified_scalar (χ : ContinuousQuasiChar K⸨X⸩)
    (hχ : ∀ u ∈ unitGroup K⸨X⸩, χ u = 1) : unramified K⸨X⸩ (lift K⸨X⸩ χ) :=
  fun g hg => hχ _ ((mem_inertia_iff_recMap_mem_unitGroup _ g).mp hg)

theorem ram_scalar (v : Piece K) (χ : ContinuousQuasiChar K⸨X⸩)
    (hχ : ∀ u ∈ unitGroup K⸨X⸩, χ u = 1) :
    (tensor χ v).ram = v.ram := by
  obtain ⟨ψ, _⟩ := exists_conductor_neg_one K⸨X⸩
  exact swan_unramified _ _ v.sm ψ _ (unramified_scalar χ hχ)

variable [CharP K 3]

theorem zeroDet_scalar (v : Piece K) (χ : ContinuousQuasiChar K⸨X⸩)
    (hχ : ∀ u ∈ unitGroup K⸨X⸩, χ u = 1) :
    zeroDet (tensor χ v).V (tensor χ v).sm (tensor χ v).irr (parameterUnit K) =
      zeroDet v.V v.sm v.irr (parameterUnit K) * χ (parameterUnit K) ^ (v.rank + v.ram) := by
  let w := tensor χ v
  have h := (phi_numerical K standardPsi0 standard_ne_one w.V w.sm w.irr).trans
    (numerical_unramified K standardPsi0 standard_ne_one v.V v.sm _
      (unramified_scalar χ hχ) _ (atParameter_rec K))
  rw [← phi_numerical K standardPsi0 standard_ne_one v.V v.sm v.irr,
    ← artin_total K standardPsi0 standard_ne_one v.V v.sm v.irr,
    lift_apply, atParameter_rec] at h
  change (-1 : ℂ) ^ (w.rank + w.ram) * fourierD K standardPsi0 w.V w.sm w.irr =
    (χ (parameterUnit K) : ℂ) ^ (v.rank + v.ram) *
      ((-1 : ℂ) ^ (v.rank + v.ram) * fourierD K standardPsi0 v.V v.sm v.irr) at h
  rw [show w.rank = v.rank from rank_tensor χ v, show w.ram = v.ram from ram_scalar v χ hχ,
    mul_comm _ ((-1 : ℂ) ^ _ * _), mul_assoc] at h
  apply Units.ext
  rw [Units.val_mul, Units.val_pow_eq_pow_val, zeroDet_value, zeroDet_value]
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

end Piece

namespace Germ

theorem ram_scalar (L : Germ K) (χ : ContinuousQuasiChar K⸨X⸩)
    (hχ : ∀ u ∈ unitGroup K⸨X⸩, χ u = 1) :
    ram (L.map (Piece.tensor χ)) = ram L := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.map_cons, ram_cons, ram_cons, ih, Piece.ram_scalar v χ hχ]

variable [CharP K 3]

theorem symbol_scalar (L : Germ K) (χ : ContinuousQuasiChar K⸨X⸩)
    (hχ : ∀ u ∈ unitGroup K⸨X⸩, χ u = 1) :
    symbol (L.map (Piece.tensor χ)) =
      symbol L * χ (parameterUnit K) ^ (rank L + ram L) := by
  induction L with
  | nil => simp [rank, ram]
  | cons v L ih =>
    rw [List.map_cons, symbol_cons, symbol_cons, Piece.zeroDet_scalar v χ hχ, ih,
      rank_cons, ram_cons, add_add_add_comm, pow_add _ (v.rank + v.ram) (rank L + ram L)]
    exact mul_mul_mul_comm _ _ _ _

end Germ

open AffineEtale LaurentConstants
open scoped Polynomial

/-- The reduced symbol for a sheaf with constant scalar one is supplied by
a character of the arithmetic fundamental group of the affine line. -/
def IntegralSymbol (ι : ℂ ≃+* PadicAlgCl 2) (k : Type) [Field k] [Finite k] [CharP k 3] : Prop :=
  ∀ (H : Sheaf ι k), H.α = 1 → ∀ (A : Family k), H.expand .zero A → ∀ (d : ℕ),
    (∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      Germ.rank (A K y) + Germ.ram (A K y) = d) →
    ∀ n : ℕ, ∃ χ : Character (genericPoint k[X]) (ModGroup ι n),
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        reduce ι n (Germ.symbol (A K y)) = χ.value y

variable {k : Type} [Field k] {ι : ℂ ≃+* PadicAlgCl 2}

private theorem scalar_family (α : ℂˣ) :
    ∃ f : Fourier.Family k, (Line.constant α).realizes .zero f ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        (∀ u ∈ unitGroup K⸨X⸩, f K y u = 1) ∧
          f K y (parameterUnit K) = α ^ constDegree (y.comp Polynomial.C) := by
  have h (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :=
    exists_unramified_value K⸨X⸩ (parameterUnit K) (parameterUnit_ord K)
      (α ^ constDegree (y.comp Polynomial.C))
  let f : Fourier.Family k := fun K _ _ _ y => (h K y).choose
  refine ⟨f, ?_, fun K _ _ _ y => (h K y).choose_spec⟩
  intro K _ _ _ y g
  obtain ⟨hu,hπ⟩ := (h K y).choose_spec
  rw [Line.value,Line.constant]
  change (α ^ constDegree (y.comp Polynomial.C)) ^ unitOrder K⸨X⸩ (recMap K⸨X⸩ g) * 1 = _
  conv_rhs =>
    rw [Evaluation.decompose (recMap K⸨X⸩ g), map_mul, map_zpow,
      hu _ ((mem_unitGroup_iff_ord_eq_zero _ _).mpr (Evaluation.unitPart_ord _)), hπ]

variable [Finite k] [CharP k 3]

/-- Remove the constant Frobenius scalar before applying the integral
symbol theorem. Restoring it contributes its total-dimension power. -/
theorem symbol_line (hc : IntegralSymbol ι k) (A : Family k) (h : Realized ι .zero A)
    (d : ℕ) (hd : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      Germ.rank (A K y) + Germ.ram (A K y) = d) (n : ℕ) :
    WeilLine (k := k) (fun K _ _ _ y => reduce ι n (Germ.symbol (A K y))) := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨f,hf,hv⟩ := scalar_family (k := k) H.α⁻¹
  let L : Line k := Line.constant H.α⁻¹
  have he : (H.tensor L).α = 1 := mul_inv_cancel H.α
  have hd' (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :
      Germ.rank (twistFamily A f K y) + Germ.ram (twistFamily A f K y) = d := by
    rw [twistFamily, Germ.rank_tensor, Germ.ram_scalar _ _ (hv K y).1, hd]
  obtain ⟨χ,hχ⟩ := hc _ he _ (H.expand_tensor L hH hf) d hd' n
  refine ⟨reduce ι n (H.α ^ d), χ, ?_⟩
  intro K _ _ _ y
  rw [← hχ K y, twistFamily, Germ.symbol_scalar _ _ (hv K y).1, hd K y,
    (hv K y).2, pow_right_comm H.α⁻¹, inv_pow, inv_pow, ← map_pow, ← map_mul,
    mul_comm _ (Germ.symbol _ * _), mul_assoc, inv_mul_cancel, mul_one]

end GL3LLC.Fourier.Geometry
