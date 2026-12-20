import GL3LLC.LaurentCubicBasis
import GL3LLC.LaurentConnectionResidue
import GL3LLC.WittUnitRule
import GL3LLC.LaurentExtension
import GL3LLC.CubicIwahoriBasis

/-!
# The trace and connection residues for the cubic coordinate matrices

The derivation is entrywise in the ordered basis u²,u,1. Both
identities hold without a separability assumption and give the
additive phases with the same normalizations as the characters.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields
namespace GL3LLC.LaurentEmbedding.Extension
open HahnSeries
noncomputable section
variable {k : Type} [Field k] [Finite k] (T : k⸨X⸩) (hT : 0<T.order) (h3 : T.order = 3)

open Fourier WittPolar

theorem connection_residue (z x : k⸨X⸩) :
    LaurentSupport.residue ((matrix T hT h3 z *
        (matrix T hT h3 x).map (LaurentSeries.derivative k)).trace) =
      LaurentSupport.residue (z * LaurentSeries.derivative k x) :=
  Frame.connection_residue _ (realizes T hT h3 z) (realizes T hT h3 x)

omit [Finite k] in
theorem derivative_parameter :
    LaurentSeries.derivative k (single 1 1 : k⸨X⸩) = 1 := by
  ext i
  rw [LaurentSupport.derivative_coeff]
  by_cases h : i = 0
  · subst i; simp
  rw [coeff_single_of_ne (by omega), mul_zero,coeff_one,if_neg h]

include h3

theorem trace_residue (z : k⸨X⸩) :
    LaurentSupport.residue (Algebra.trace k⸨X⸩ (Extension T hT) (identify T hT z)) =
      LaurentSupport.residue (z * LaurentSeries.derivative k T) := by
  have hh := frame_scalar T hT (cubicIndex T h3) (single 1 1)
  rw [embed_X] at hh
  have he := Frame.connection_residue _ (realizes T hT h3 z) hh
  have hd : (Matrix.scalar (Fin 3) (single 1 1 : k⸨X⸩)).map
      (LaurentSeries.derivative k) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    simp [h]
  rw [hd,mul_one,trace_matrix] at he
  exact he

theorem log_trace_residue (z : k⸨X⸩) :
    (Algebra.trace k⸨X⸩ (Extension T hT) (identify T hT z)).coeff 0 =
      LaurentSupport.residue (z * LaurentSeries.derivative k T / T) := by
  have he : identify T hT (z/T) = (single (-1) 1 : k⸨X⸩) • identify T hT z := by
    rw [Algebra.smul_def,algebraMap_apply, RatFunc.single_zpow,map_zpow₀,
      embed_X,zpow_neg_one, ← map_mul, div_eq_inv_mul]
  have h := trace_residue T hT h3 (z/T)
  rw [he,map_smul,smul_eq_mul,LaurentSupport.residue_single_neg_one_mul,one_mul,LaurentSupport.logResidue] at h
  rw [show z/T * LaurentSeries.derivative k T = z * LaurentSeries.derivative k T / T by ring]
    at h
  exact h

variable [CharP k 3]

theorem trace_phase (z : k⸨X⸩) :
    (laurentPsi k).character
      (Algebra.trace k⸨X⸩ (Extension T hT) (identify T hT z)) =
      (laurentPsi k).character (traceWeight T z) := by
  rw [traceWeight,laurentPsi_units,laurentPsi_units,coeff_single_mul,one_mul,zero_sub,
    log_trace_residue T hT h3]
  rfl

theorem connection_phase (z x : k⸨X⸩) :
    (laurentPsi k).character
      ((matrix T hT h3 z * (matrix T hT h3 x).map (LaurentSeries.derivative k)).trace) =
      (laurentPsi k).character (single 1 1 * (z / T * LaurentSeries.derivative k x)) := by
  have hh := connection_residue T hT h3 (z/T) x
  have he : matrix T hT h3 (z/T) = (single (-1) 1 : k⸨X⸩) • matrix T hT h3 z := by
    unfold matrix
    rw [show identify T hT (z/T) = (single (-1) 1 : k⸨X⸩) • identify T hT z by
      rw [Algebra.smul_def,algebraMap_apply, RatFunc.single_zpow,map_zpow₀,
        embed_X,zpow_neg_one, ← map_mul, div_eq_inv_mul], map_smul]
  rw [he, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    LaurentSupport.residue_single_neg_one_mul,one_mul,LaurentSupport.logResidue] at hh
  rw [laurentPsi_units,laurentPsi_units,coeff_single_mul,one_mul,zero_sub,hh]
  rfl

end
end GL3LLC.LaurentEmbedding.Extension
