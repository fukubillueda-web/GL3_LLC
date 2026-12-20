import GL3LLC.WittPolarCount
import GL3LLC.LaurentResidueCharacter
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Exhaustion of bounded characters on principal units

The dual of the quotient from depth one to depth N+1 has the same
cardinality as the standard polar Witt representatives of weight at
most N. Hence injectivity on principal units implies surjectivity there.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open CloseFields
noncomputable section

section Principal

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (N : ℕ)

private abbrev Q := UnitFiltrationQuotient F 1 (N + 1) (Nat.succ_pos N)

private def principalDual (ν : ContinuousQuasiChar F)
    (hν : QuasiCharTrivialOnUnitFiltration F ν (N + 1)) : Q F N →* ℂˣ :=
  QuotientGroup.lift (unitFiltrationInside F (Nat.succ_pos N))
    (ν.toMonoidHom.comp (unitFiltration F 1).subtype)
    fun u hu => hν u.val ((mem_unitFiltrationInside F _ u).mp hu)

private theorem principalDual_ext (χ ν : ContinuousQuasiChar F)
    (hχ : QuasiCharTrivialOnUnitFiltration F χ (N + 1))
    (hν : QuasiCharTrivialOnUnitFiltration F ν (N + 1))
    (h : principalDual F N χ hχ = principalDual F N ν hν) :
    ∀ x ∈ unitFiltration F 1, χ x = ν x := by
  intro x hx
  exact DFunLike.congr_fun h (QuotientGroup.mk' (unitFiltrationInside F (Nat.succ_pos N)) ⟨x,hx⟩)

private def dualSelf (G : Type) [CommGroup G] [Finite G] : (G →* ℂˣ) ≃ G :=
  (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv

end Principal

/-- Every principal-unit character of the prescribed depth is attained by
any family indexed by standard vectors and separated on principal units. -/
theorem covers_principal {k : Type} [Field k] [Finite k] (N : ℕ)
    (χ : {a : Vector k N // Standard a ∧ Fil N a} → ContinuousQuasiChar k⸨X⸩)
    (hχ : ∀ a, QuasiCharTrivialOnUnitFiltration k⸨X⸩ (χ a) (N+1))
    (hinj : ∀ a b, (∀ x ∈ unitFiltration k⸨X⸩ 1, χ a x = χ b x) → a = b)
    (ν : ContinuousQuasiChar k⸨X⸩)
    (hν : QuasiCharTrivialOnUnitFiltration k⸨X⸩ ν (N+1)) :
    ∃ a, ∀ x ∈ unitFiltration k⸨X⸩ 1, ν x = χ a x := by
  let e := dualSelf (Q k⸨X⸩ N)
  let f := fun a => e (principalDual k⸨X⸩ N (χ a) (hχ a))
  have hi : Function.Injective f := fun a b h =>
    hinj a b (principalDual_ext k⸨X⸩ N _ _ _ _ (e.injective h))
  have hres : residueCard k⸨X⸩ = Nat.card k := by
    letI := residueFieldFintype k⸨X⸩
    rw [← Nat.card_congr (laurentResidue k).symm.toEquiv, Nat.card_eq_fintype_card]
    rfl
  have he : Nat.card {a : Vector k N // Standard a ∧ Fil N a} =
      Nat.card (Q k⸨X⸩ N) := by
    rw [standard_card, Q, unitFiltrationQuotient_card, hres]
    simp
  obtain ⟨a,ha⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,he⟩).surjective
    (e (principalDual k⸨X⸩ N ν hν))
  exact ⟨a, principalDual_ext k⸨X⸩ N _ _ hν (hχ a) (e.injective ha.symm)⟩

end

end GL3LLC.WittPolar
