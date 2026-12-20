import GL3LLC.LaurentTraceFormula
import GL3LLC.LaurentNearMatrix

/-!
# The character correction under a change of cubic embedding

For a nearby parameter the Taylor correction to the multiplication
operator gives an Artin–Schreier phase. Its quadratic remainder has
positive order, even for a test element of nonzero valuation.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.LaurentEmbedding.Extension

open HahnSeries Fourier WittPolar Section17IwahoriPowers
noncomputable section
variable {k : Type} [Field k] [Finite k] [CharP k 3]

/-- A positive-order scalar gives the trivial Artin–Schreier character
on the entire multiplicative group. -/
theorem asChar_positive {f : k⸨X⸩} (hf : AtLeast 1 f) : asChar k f = 1 := by
  apply DFunLike.ext
  intro x
  rw [asChar_euler]
  have hx := ord_laurent x.ne_zero
  have he := euler_mem_lattice k ((mem_lattice _).mpr hx.ge)
  have hm : f * euler k (x:k⸨X⸩) / (x:k⸨X⸩) ∈ lattice k⸨X⸩ 1 := by
    rw [div_mem_lattice_iff _ _ _ _ _ hx,add_comm]
    exact mul_mem_lattice _ ((lattice_iff _ _).mpr hf) he
  exact ((laurentPsi k).trivialOnLattice_iff _).mpr (by rw [laurentPsi_conductor];decide) _ hm

variable (T U : k⸨X⸩) (hT : 0 < T.order) (hU : 0 < U.order)
  (h3 : T.order = 3) (h3' : U.order = 3)
  (a : ℤ) (ha : 0 < a) (hc : (a : WithTop ℤ) ≤ (U/T-1).orderTop)
  (β : k⸨X⸩) (hdepth : 0 < β.order + 2*a)

include hT hU ha hc hdepth in
theorem asChar_shift :
    asChar k (β*T/U - β) = asChar k (-(β * ((U-T)/T))) := by
  have htn := parameter_ne_zero T hT
  have hun := parameter_ne_zero U hU
  have hi := AtLeast.of_order U⁻¹
  have hinv : (U⁻¹).order = -U.order := by
    simpa only [zpow_neg_one, mul_neg_one] using order_zpow U hun (-1)
  rw [hinv,order_congr T U hT hU a ha hc] at hi
  have hε : AtLeast a (U/T-1) := hc
  have hcorr := asChar_positive
    ((((AtLeast.of_order β).mul (hε.mul hε)).mul ((AtLeast.of_order T).mul hi)).weaken (by omega))
  rw [show β*T/U - β =
    -(β * ((U-T)/T)) + β * ((U/T-1)*(U/T-1)) * (T * U⁻¹) by
      field_simp
      ring, asChar_add, hcorr]
  apply DFunLike.ext
  intro x
  rw [ContinuousQuasiChar.mul_apply, show (1 : ContinuousQuasiChar k⸨X⸩) x = 1 from rfl, mul_one]

local notation "M₀" => matrix T hT h3
local notation "M₁" => matrix U hU h3'

include ha hc hdepth in
/-- The exact value of the old matrix phase on the quotient of
the two embeddings, for every element of the multiplicative group. -/
theorem near_phase (x : k⸨X⸩ˣ) :
    (laurentPsi k).character
      ((M₀ β * (M₀ ((x:k⸨X⸩)⁻¹) * M₁ (x:k⸨X⸩) - 1)).trace) =
    asChar k (β*T/U - β) x := by
  have ht := IwahoriTraceDual.trace_mem _ (IwahoriTraceDual.mul_mem _
    (matrix_mem T hT h3 β)
    (matrix_ratio_taylor T U hT hU h3 h3' a ha hc _ x.ne_zero))
  have hψ := ((laurentPsi k).trivialOnLattice_iff _).mpr
    (by rw [laurentPsi_conductor]; omega) _ ht
  rw [mul_add, ← mul_assoc (M₀ β) (M₀ _), ← matrix_mul, Matrix.trace_add,
    ContinuousAddChar.map_add_eq_mul] at hψ
  have h := eq_inv_of_mul_eq_one_left hψ
  have hn (z : k⸨X⸩) : (laurentPsi k).character (-z) = ((laurentPsi k).character z)⁻¹ :=
    AddChar.map_neg_eq_inv (laurentPsi k).character.toAddChar z
  rw [h, ← hn, ← Matrix.trace_neg, ← neg_mul,
    show ∀ z, -(M₀ z) = M₀ (-z) by intro z; unfold matrix; rw [map_neg,map_neg],
    connection_phase, asChar_shift T U hT hU a ha hc β hdepth, asChar_apply]
  congr 1
  ring

end
end GL3LLC.LaurentEmbedding.Extension
