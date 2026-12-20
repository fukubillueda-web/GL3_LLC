import GL3LLC.WeilOpenNormal
import Mathlib.RingTheory.IntegralDomain

/-!
# A cyclic field trivializing a Weil character

The open kernel of a finite-image character cuts out a Galois
extension. Its Galois group identifies with the character image,
a finite subgroup of the complex units.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem cyclic_trivialization (χ : ContinuousQuasiChar F) (n : ℕ)
    (hn : (lift F χ).ker.index = n) (hp : 0 < n) :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T),
      IsCyclic (T ≃ₐ[F] T) ∧ Module.finrank F T = n ∧
        ∀ g : W T, lift F χ (inclusion F T g) = 1 := by
  obtain ⟨T,f,v,t,l,a,e,d,hg,he,hd⟩ := exists_inclusion F (lift F χ).ker
    (hn.trans_ne hp.ne') (smooth_lift F χ)
  let r := (inclusionQuotientEquiv F T).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq he).trans
      (QuotientGroup.quotientKerEquivRange (lift F χ)))
  letI : Finite (lift F χ).range := Finite.of_equiv _ r.toEquiv
  refine ⟨T,f,v,t,l,a,e,d,hg,isCyclic_of_injective r.toMonoidHom r.injective,hd.trans hn,?_⟩
  intro g
  rw [← MonoidHom.mem_ker, ← he]
  exact ⟨g, rfl⟩

end GL3LLC.LocalWeil
