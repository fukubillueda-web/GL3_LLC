import GL3LLC.TamePowerFields
import GL3LLC.TamePowerIsomorphisms
import GL3LLC.LaurentFieldCoordinates

/-!
# Classification by tame power fields

A totally ramified extension of degree prime to three admits an order-one
generator whose power is a base uniformizer times a Teichmüller unit.
For a Laurent base this realizes the extension as a power field.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

namespace PowerField

/-- The tame power equation for an arbitrary choice of base uniformizer. -/
theorem exists_generator (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP F 3] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (n : ℕ) (hp : ¬ 3 ∣ n) (hd : Module.finrank F E = n) (hr : residueDegree F E = 1)
    (t : Fˣ) (ht : ord F (t : F) = 1) :
    ∃ (a : (ResidueField F)ˣ) (u : Eˣ), ord E (u : E) = 1 ∧
      (u : E)^n = algebraMap F E ((teichmuller F a : F) * (t : F)) := by
  letI : CharP E 3 := CharP.of_ringHom_of_ne_zero (algebraMap F E) 3 (by decide)
  letI : CharP (ResidueField E) 3 :=
    CharP.of_ringHom_of_ne_zero (residueMap E) 3 (by decide)
  have ho : ord E (algebraMap F E (t : F)) = ↑(n : ℤ) := by
    rw [finrank_eq_ramificationIndex_mul_residueDegree, hr, mul_one] at hd
    rw [ord_algebraMap, ht, hd, ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  obtain ⟨u,c,hu,he⟩ := normalize_order E (ringChar.eq _ 3) (n : ℤ) (by simpa using hp) _ ho
  have hs : Function.Surjective (extensionResidueMap F E) := by
    rw [residueDegree_eq_finrank_residueField] at hr
    letI : Module.Free (ResidueField F) (ResidueField E) :=
      Module.Free.of_divisionRing (ResidueField F) (ResidueField E)
    exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).surjective
  obtain ⟨a,ha⟩ := hs ((c⁻¹ : (ResidueField E)ˣ) : ResidueField E)
  have ha₀ : a ≠ 0 := fun h => (c⁻¹ : (ResidueField E)ˣ).ne_zero
    (ha.symm.trans (by rw [h, map_zero]))
  refine ⟨Units.mk0 a ha₀, u, hu, ?_⟩
  rw [map_mul, teichmuller_extension, Units.val_mk0, ha, he, zpow_natCast, ← mul_assoc,
    ← Subring.coe_mul, ← map_mul, Units.inv_mul, map_one, Subring.coe_one, one_mul]

variable (k : Type) [Field k] [Finite k] [CharP k 3]

/-- All totally ramified extensions of degree prime to three occur among
the Laurent power fields. No separability hypothesis is required. -/
theorem classification (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra k⸨X⸩ E] [ValuativeExtension k⸨X⸩ E]
    [Module.Finite k⸨X⸩ E] (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n)
    (hd : Module.finrank k⸨X⸩ E = n) (hr : residueDegree k⸨X⸩ E = 1) :
    ∃ a : (ResidueField k⸨X⸩)ˣ, Nonempty (PowerField n hn a ≃ₐ[k⸨X⸩] E) := by
  obtain ⟨a,u,_,he⟩ := exists_generator k⸨X⸩ E n hp hd hr (parameterUnit k) (parameterUnit_ord k)
  obtain ⟨e,_⟩ := TamePowerIsomorphisms.exists_iso k⸨X⸩ (PowerField n hn a) E n hn
    (degree n hn a) hd (residue n hn a) (uniformizer n hn a) u (parameterUnit k) a a
    (uniformizer_ord n hn a) (uniformizer_pow n hn a) he 1 (by simp)
  exact ⟨a,⟨e⟩⟩

end PowerField

end GL3LLC.Fourier
