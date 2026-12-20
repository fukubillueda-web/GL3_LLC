import GL3LLC.FourierGaussianExtension
import GL3LLC.FourierTamePower
import GL3LLC.WeilRestrictionTwist

/-!
# Gaussian normalization through the tame power cover

The norm preserves the order of a local unit in a totally ramified
extension. Thus the Gaussian line restricts without a change of its
Frobenius scalar, and the raw transform comparison gives a comparison
with both Gaussian twists included.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.TamePower

open LocalWeil MonomialInduction CategoryTheory

variable (k : Type) [Field k] [Finite k] [CharP k 3] (a : ℕ) (ha : 0 < a)
  (hmod : a ≡ 1 [MOD 3])

theorem Q_inclusion (g : W k⸨X⸩) :
    letI := separable_of_modEq k a ha hmod
    Q k (inclusion k⸨X⸩ (FieldExt k a ha) g) = Q k g := by
  letI := separable_of_modEq k a ha hmod
  have h : unitOrder k⸨X⸩ (recMap k⸨X⸩ (inclusion k⸨X⸩ (FieldExt k a ha) g)) =
      unitOrder k⸨X⸩ (recMap k⸨X⸩ g) := by
    apply WithTop.coe_eq_coe.mp
    rw [← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder, recMap_inclusion,
      coe_normUnits, ord_norm, residue, one_nsmul]
    rfl
  rw [Q_degree (RingHom.id k), Q_degree (RingHom.id k), h]

/-- A restriction isomorphism survives tensoring on both sides by the
inverse Gaussian line. -/
theorem normalize_iso (V U : FDRep ℂ (W k⸨X⸩)) :
    letI := separable_of_modEq k a ha hmod
    Nonempty (restrict k⸨X⸩ (FieldExt k a ha) V ≅ U) →
      Nonempty (restrict k⸨X⸩ (FieldExt k a ha) (twist V (Q k)⁻¹) ≅ twist U (Q k)⁻¹) := by
  letI := separable_of_modEq k a ha hmod
  rintro ⟨i⟩
  have he : ((Q k)⁻¹).comp (inclusion k⸨X⸩ (FieldExt k a ha)) = (Q k)⁻¹ := by
    apply MonoidHom.ext
    intro g
    exact congrArg Inv.inv (Q_inclusion k a ha hmod g)
  change Nonempty (twist (restrict k⸨X⸩ (FieldExt k a ha) V)
    (((Q k)⁻¹).comp (inclusion k⸨X⸩ (FieldExt k a ha))) ≅ twist U (Q k)⁻¹)
  rw [he]
  let U' : FDRep ℂ (W (FieldExt k a ha)) := U
  let μ : W (FieldExt k a ha) →* ℂˣ := (Q k)⁻¹
  have j := twistRestrictIso k⸨X⸩ (FieldExt k a ha) V U' i μ
  exact ⟨j⟩

end GL3LLC.Fourier.TamePower
