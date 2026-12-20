import GL3LLC.LaurentEmbeddingBasis
import GL3LLC.WittCritical

/-!
# The actual local field extension defined by a Laurent parameter

The target is a type copy with its original valuation and topology.
Its scalar structure, given by substitution, depends on the parameter.
This permits several cubic embeddings and the tame parameter to be
used in a single statement without confusing their scalar actions.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.LaurentEmbedding

open HahnSeries Fourier WittPolar

noncomputable section

variable {k : Type} [Field k] (T : k⸨X⸩) (hT : 0 < T.order)

/-- The same Laurent field viewed over the smaller field via T. -/
def Extension (T : k⸨X⸩) (_ : 0 < T.order) := k⸨X⸩

namespace Extension

instance field : Field (Extension T hT) := inferInstanceAs (Field k⸨X⸩)
instance valuation : ValuativeRel (Extension T hT) := inferInstanceAs (ValuativeRel k⸨X⸩)
instance topology : TopologicalSpace (Extension T hT) := inferInstanceAs (TopologicalSpace k⸨X⸩)
instance localField [Finite k] : IsNonarchimedeanLocalField (Extension T hT) :=
  inferInstanceAs (IsNonarchimedeanLocalField k⸨X⸩)
instance char [CharP k 3] : CharP (Extension T hT) 3 := inferInstanceAs (CharP k⸨X⸩ 3)

/-- The target coordinate u, kept separate from the base coordinate. -/
def identify : k⸨X⸩ ≃+* Extension T hT := RingEquiv.refl _

instance algebra : Algebra k⸨X⸩ (Extension T hT) :=
  ((identify T hT).toRingHom.comp (embed T hT).toRingHom).toAlgebra

theorem algebraMap_apply (x : k⸨X⸩) :
    algebraMap k⸨X⸩ (Extension T hT) x = identify T hT (embed T hT x) := rfl

theorem parameter :
    algebraMap k⸨X⸩ (Extension T hT) (single 1 1) = identify T hT T := by
  rw [algebraMap_apply,embed_X]

instance finite : Module.Finite k⸨X⸩ (Extension T hT) :=
  LaurentEmbedding.finite T hT (identify T hT) (algebraMap_apply T hT)

theorem degree : Module.finrank k⸨X⸩ (Extension T hT) = T.order.toNat :=
  LaurentEmbedding.finrank T hT (identify T hT) (algebraMap_apply T hT)

variable [Finite k]

@[simp] theorem order_identify (x : k⸨X⸩) :
    ord (Extension T hT) (identify T hT x) = ord k⸨X⸩ x := rfl

theorem order_parameter :
    ord (Extension T hT) (identify T hT T) = (T.order : WithTop ℤ) := by
  rw [order_identify, ord_laurent (parameter_ne_zero T hT)]

instance extendsValuation : ValuativeExtension k⸨X⸩ (Extension T hT) where
  vle_iff_vle a b := by
    rw [← ord_le_ord_iff,← ord_le_ord_iff,algebraMap_apply,algebraMap_apply,
      order_identify,order_identify]
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb,ha]
    rw [ord_laurent ha,ord_laurent hb,ord_laurent ((map_ne_zero_iff (embed T hT) (embed T hT).injective).mpr ha),
      ord_laurent ((map_ne_zero_iff (embed T hT) (embed T hT).injective).mpr hb),embed_order,embed_order,
      WithTop.coe_le_coe,WithTop.coe_le_coe,mul_le_mul_iff_right₀ hT]

theorem ramification : ramificationIndex k⸨X⸩ (Extension T hT) = T.order.toNat := by
  have hh := ord_algebraMap k⸨X⸩ (Extension T hT) (single 1 1)
  rw [parameter,order_parameter,laurent_ord_monomial,← WithTop.coe_nsmul,
    WithTop.coe_eq_coe,nsmul_eq_mul,mul_one] at hh
  omega

theorem residue : residueDegree k⸨X⸩ (Extension T hT) = 1 := by
  have he := finrank_eq_ramificationIndex_mul_residueDegree k⸨X⸩ (Extension T hT)
  rw [degree,ramification] at he
  exact Nat.eq_of_mul_eq_mul_left (show 0 < T.order.toNat by omega)
    (he.symm.trans (Nat.mul_one _).symm)

def uniformizer : ringOfIntegers (Extension T hT) :=
  ⟨identify T hT (single 1 1), (mem_lattice_zero_iff _).mp
    (by rw [mem_lattice,order_identify,laurent_ord_monomial];simp)⟩

@[simp] theorem uniformizer_coe :
    (uniformizer T hT : Extension T hT) = identify T hT (single 1 1) := rfl

theorem uniformizer_isUniformizer :
    (ValuativeRel.valuation _).IsUniformizer (uniformizer T hT : Extension T hT) := by
  rw [← ord_eq_one_iff_isUniformizer,uniformizer_coe,order_identify,laurent_ord_monomial]
  rfl

end Extension
end
end GL3LLC.LaurentEmbedding
