import GL3LLC.LocalWeilGalois
import GL3LLC.CyclicCubicQuotient
import GL3LLC.CyclicMonomialSelfTwist

/-!
# Nine self-twists for the actual induced Weil representation

Lift the generator to W_F, use the exact kernel of projection to
identify conjugation on W_E, and transport the character quotient by
local reciprocity. The two independent self-twists come from explicit
operators in the induced representation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open MonomialInduction CubicNormalOverfield CubicEmbeddingRepresentation CyclicCubicQuotient
open scoped Classical CubicNormalOverfield

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]

/-- The conjugation square of local reciprocity, restricted to the
Weil groups and written on inverse reciprocity maps. Sharifi, Algebraic
Number Theory, Proposition 9.2.7, third square. The field automorphism
is the restriction of the conjugating element in the chosen closures.
Inverting both reciprocity conventions preserves the equality.
https://www.math.ucla.edu/~sharifi/notes/algnum-ch09.html -/
axiom recMap_conjugation (t : W F) (h h' : W E)
    (he : inclusion F E h' = t * inclusion F E h * t⁻¹) :
    recMap E h' = Units.map (projection F E (galoisEmbedding F E) t).toAlgHom.toMonoidHom
      (recMap E h)

/-- Conjugation on the upper Weil group through its normal image. -/
noncomputable def conjugation (t : W F) : W E ≃* W E :=
  let i := MonoidHom.ofInjective (inclusion_injective F E)
  (i.trans (MulAut.conjNormal t)).trans i.symm

theorem inclusion_conjugation (t : W F) (h : W E) :
    inclusion F E (conjugation F E t h) = t * inclusion F E h * t⁻¹ := by
  let i := MonoidHom.ofInjective (inclusion_injective F E)
  change (i (i.symm (MulAut.conjNormal t (i h)))).val = _
  rw [MulEquiv.apply_symm_apply, MulAut.conjNormal_apply]
  rfl

theorem conjugation_lift (t : W F) (χ : ContinuousQuasiChar E) (h : W E) :
    lift E χ (conjugation F E t h) =
      χ (Units.map (projection F E (galoisEmbedding F E) t).toAlgHom.toMonoidHom
        (recMap E h)) := by
  rw [lift_apply, recMap_conjugation F E t h _ (inclusion_conjugation F E t h)]

/-- The invariant, nontrivial first quotient gives nine self-twists
of Ind(χ) on the actual Weil group. -/
theorem nine_of_invariant (hdeg : Module.finrank F E = 3)
    (g : E ≃ₐ[F] E) (hg : g ≠ 1) (χ : ContinuousQuasiChar E)
    (hne : quotient g χ ≠ 1) (htriv : quotient g (quotient g χ) = 1) :
    Nat.card (SelfTwist.X (induced F E χ)) = 9 := by
  obtain ⟨t,ht⟩ := projection_surjective F E (galoisEmbedding F E) g
  have hnot : t ∉ (inclusion F E).range := by
    rw [inclusion_range_eq_ker, MonoidHom.mem_ker, ht]
    exact hg
  letI : (frame F E).i.range.Normal := inclusion_range_normal F E
  have hcard : Fintype.card (Points F E) = 3 :=
    (card_embeddings_eq_finrank F E (overfield F E)).trans hdeg
  refine (frame F E).cyclic_selfTwist_card hcard t hnot (conjugation F E t)
    (inclusion_conjugation F E t) (lift E χ) (lift E (quotient g χ)) ?_ ?_ ?_
  · intro h
    rw [conjugation_lift, ht, lift_apply, lift_apply, quotient_apply]
  · exact fun he => hne (lift_injective E (he.trans (lift_one E).symm))
  · intro h
    rw [conjugation_lift, ht, lift_apply]
    have hval := DFunLike.congr_fun htriv (recMap E h)
    rw [quotient_apply] at hval
    exact div_eq_one.mp hval

/-- Self-twist assertion of cyclic-equality-character, at the same
break and on the same character as the uniformizer calculation. -/
theorem cyclic_nine [CharP (ResidueField F) 3]
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi:E))
    (g : E ≃ₐ[F] E) (hg : g ≠ 1) (b : ℕ) (hb : 0 < b) (hp : ¬ 3 ∣ b)
    (hbreak : ord E (g (pi:E) / (pi:E) - 1) = ((b:ℤ):WithTop ℤ))
    (χ : ContinuousQuasiChar E) (hχ : IsMultiplicativeConductor E χ (2*b+1))
    (htriv : quotient g (quotient g χ) = 1) :
    Nat.card (SelfTwist.X (induced F E χ)) = 9 :=
  nine_of_invariant F E hdeg g hg χ
    (quotient_ne_one F E hdeg hres pi hpi g b hb hbreak χ hχ hp) htriv

end GL3LLC.LocalWeil
