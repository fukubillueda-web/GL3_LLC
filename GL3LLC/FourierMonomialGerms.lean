import GL3LLC.FourierGerms
import GL3LLC.FourierTameSummands

/-!
# Weil germs for monomial direct images

The map of traits sends the base parameter to a constant times the
r-th power of the upper uniformizer. Its Weil direct image is ordinary
induction. A tame line gives a germ of rank r and Swan conductor zero.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry

open LocalWeil LaurentEmbedding LaurentEmbedding.Extension HahnSeries WittPolar

noncomputable section

variable {K : Type} [Field K] [Finite K] [CharP K 3]

section Monomial

variable (r : ℕ) (hr : 0 < r) (hp : ¬ 3 ∣ r) (c : Kˣ)

omit [Finite K] [CharP K 3] in
private theorem monomial_pos (hr : 0 < r) :
    0 < (single (r : ℤ) (c : K)).order := by
  rw [order_single c.ne_zero]
  exact_mod_cast hr

/-- Induce along the actual Laurent extension defined by t = c u^r. -/
def directImage (χ : ContinuousQuasiChar K⸨X⸩) : FDRep ℂ (W K⸨X⸩) :=
  letI := separable_of_tame _ (monomial_pos r c hr) r (order_single c.ne_zero) hp
  induced K⸨X⸩ (Extension _ (monomial_pos r c hr)) χ

theorem directImage_finrank (χ : ContinuousQuasiChar K⸨X⸩) :
    Module.finrank ℂ (directImage r hr hp c χ) = r := by
  letI := separable_of_tame _ (monomial_pos r c hr) r (order_single c.ne_zero) hp
  rw [directImage, induced_finrank, Extension.degree, order_single c.ne_zero, Int.toNat_natCast]

/-- Bundle the actual irreducible summands of the direct image,
retaining its character on every element of the Weil group. -/
theorem tame_directImage (τ : ContinuousQuasiChar K⸨X⸩)
    (hτ : QuasiCharTrivialOnUnitFiltration K⸨X⸩ τ 1) :
    ∃ L : Germ K, Germ.rank L = r ∧ Germ.ram L = 0 ∧
      ∀ g, Germ.tr L g = LinearMap.trace ℂ _ ((directImage r hr hp c τ).ρ g) := by
  let hT := monomial_pos r c hr
  let E := Extension _ hT
  letI := separable_of_tame _ hT r (order_single c.ne_zero) hp
  have hd : Module.finrank K⸨X⸩ E = r := by
    unfold E
    rw [Extension.degree, order_single c.ne_zero, Int.toNat_natCast]
  obtain ⟨l, hl, htr, hrk⟩ :=
    tame_induced_summands K E (residue _ hT) (by rwa [hd]) τ hτ
  let piece : {V // V ∈ l} → Piece K := fun V =>
    ⟨V.val, (hl _ V.property).1, (hl _ V.property).2.1⟩
  refine ⟨l.attach.map piece, ?_, ?_, ?_⟩
  · rw [Germ.rank, List.map_map]
    exact (congrArg List.sum (List.attach_map_val
      (f := fun V : FDRep ℂ (W K⸨X⸩) => Module.finrank ℂ V))).trans (hrk.trans hd)
  · rw [Germ.ram, List.map_map, List.sum_eq_zero_iff]
    intro n hn
    obtain ⟨V, _, rfl⟩ := List.mem_map.mp hn
    exact (hl V.val V.property).2.2
  · intro g
    rw [Germ.tr, List.map_map]
    exact (congrArg List.sum (List.attach_map_val
      (f := fun V : FDRep ℂ (W K⸨X⸩) => LinearMap.trace ℂ _ (V.ρ g)))).trans (htr g).symm

end Monomial

omit [CharP K 3] in
private theorem induction_congr {T U : K⸨X⸩} (hT : 0 < T.order) (hU : 0 < U.order)
    [Algebra.IsSeparable K⸨X⸩ (Extension T hT)]
    [Algebra.IsSeparable K⸨X⸩ (Extension U hU)]
    (χ : ContinuousQuasiChar K⸨X⸩) (he : T = U) :
    induced K⸨X⸩ (Extension T hT) (show ContinuousQuasiChar (Extension T hT) from χ) =
      induced K⸨X⸩ (Extension U hU) (show ContinuousQuasiChar (Extension U hU) from χ) := by
  subst U
  rfl

/-- Above three the tame parameter is the reciprocal of the critical
monomial, with leading coefficient c⁻¹. -/
theorem directImage_eq_input (m : ℕ) (hp : ¬ 3 ∣ m) (hm : 3 < m) (c : Kˣ)
    (χ : ContinuousQuasiChar K⸨X⸩) :
    directImage (Fourier.r m) (r_pos m hp) (r_prime_to_three m hp) c⁻¹ χ =
      Fourier.input m hp c χ := by
  letI := tame_separable m c hp
  letI := separable_of_tame _ (monomial_pos (Fourier.r m) c⁻¹ (r_pos m hp))
    (Fourier.r m) (order_single (c⁻¹).ne_zero) (r_prime_to_three m hp)
  apply induction_congr (monomial_pos (Fourier.r m) c⁻¹ (r_pos m hp))
    (tameParameter_pos m c hp) χ
  rw [tameParameter, if_neg hm.not_gt, criticalB, inv_single, Units.val_inv_eq_inv_val]
  congr 2
  unfold Fourier.r
  omega

end

end GL3LLC.Fourier.Geometry
