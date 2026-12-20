import GL3LLC.LaurentFrame
import GL3LLC.LaurentExtension
import GL3LLC.CubicIwahoriBasis

/-!
# Cubic Laurent coordinates and the matrix model

The power basis for the substitution is reindexed in descending
order to agree with the upper Iwahori convention.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields
namespace GL3LLC.LaurentEmbedding.Extension
open HahnSeries
noncomputable section
variable {k : Type} [Field k] [Finite k] (T : k⸨X⸩) (hT : 0<T.order) (h3 : T.order = 3)

omit [Finite k] in
include h3 in
theorem cubic_degree : Module.finrank k⸨X⸩ (Extension T hT) = 3 := by
  rw [degree,h3];rfl

omit [Finite k] in
def cubicIndex : Fin 3 ≃ Fin T.order.toNat :=
  Fin.revPerm.trans (finCongr (by rw [h3];rfl))

omit [Finite k] in
theorem cubicIndex_val (i : Fin 3) : (cubicIndex T h3 i).val = 2 - i.val := by
  simp only [cubicIndex, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.revPerm_apply,
    Fin.val_rev]
  omega

abbrev cubicBasis :=
  CubicIwahoriBasis.basis k⸨X⸩ (Extension T hT) (cubic_degree T hT h3)
    (residue T hT) (uniformizer T hT) (uniformizer_isUniformizer T hT)

abbrev matrix (x : k⸨X⸩) :=
  CubicIwahoriBasis.emb k⸨X⸩ (Extension T hT) (cubic_degree T hT h3)
    (residue T hT) (uniformizer T hT) (uniformizer_isUniformizer T hT) (identify T hT x)

theorem cubicBasis_apply (i : Fin 3) :
    cubicBasis T hT h3 i = identify T hT (single ((cubicIndex T h3 i).val : ℤ) 1) := by
  rw [cubicBasis,CubicIwahoriBasis.basis_apply,uniformizer_coe,← map_pow,
    single_pow,nsmul_eq_mul,mul_one,one_pow,cubicIndex_val]

theorem cubicBasis_eq :
    cubicBasis T hT h3 = (basis T hT (identify T hT) (algebraMap_apply T hT)).reindex
      (cubicIndex T h3).symm := by
  apply DFunLike.ext
  intro i
  rw [cubicBasis_apply,Module.Basis.reindex_apply,Equiv.symm_symm,basis_apply]

theorem cubicBasis_repr (x : k⸨X⸩) (i : Fin 3) :
    (cubicBasis T hT h3).repr (identify T hT x) i = coords T hT x (cubicIndex T h3 i) := by
  rw [cubicBasis_eq,Module.Basis.repr_reindex,Finsupp.mapDomain_equiv_apply,
    Equiv.symm_symm,basis_repr]

theorem matrix_apply (x : k⸨X⸩) (i j : Fin 3) :
    matrix T hT h3 x i j =
      coords T hT (x * single ((cubicIndex T h3 j).val:ℤ) 1) (cubicIndex T h3 i) := by
  rw [matrix,CubicIwahoriBasis.emb_apply]
  change (cubicBasis T hT h3).repr (identify T hT x * cubicBasis T hT h3 j) i = _
  rw [cubicBasis_apply,← map_mul,cubicBasis_repr]

theorem realizes (x : k⸨X⸩) :
    (frame T hT (cubicIndex T h3)).Realizes x (matrix T hT h3 x) :=
  frame_realizes _ _ _ x _ (matrix_apply T hT h3 x)

theorem trace_matrix (x : k⸨X⸩) :
    (matrix T hT h3 x).trace = Algebra.trace k⸨X⸩ (Extension T hT) (identify T hT x) :=
  CubicIwahoriBasis.trace_emb _ _ _ _ _ _ _

end
end GL3LLC.LaurentEmbedding.Extension
