import GL3LLC.WildRankOne
import GL3LLC.UnramifiedSelfTwists
import GL3LLC.SelfTwistDiagonal

/-!
# Weil conductor lowering in rank three

A nontrivial unramified self-twist cuts out the unramified cubic.
Otherwise the inertia restriction is irreducible, so the tame
cyclic presentation and the norm cancellation step apply.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory MonomialInduction CubicEmbeddingRepresentation CubicNormalOverfield
open scoped Classical CubicNormalOverfield

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (V : FDRep ℂ (W F))
  (hs : smooth F V) (hi : Irreducible F V) (hd : Module.finrank ℂ V = 3)

include hs hi hd

/-- The forward direction of the unramified-cubic classification
without the choice of an upper field. -/
theorem unramified_induction (h : Nat.card (unramifiedTwists F V) = 3) :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra F L) (_ : ValuativeExtension F L)
      (_ : Module.Finite F L) (_ : IsGalois F L),
      Module.finrank F L = 3 ∧ residueDegree F L = 3 ∧
      ∃ ξ : ContinuousQuasiChar L, Nonempty (V ≅ induced F L ξ) := by
  obtain ⟨μ,hμ,hu⟩ := (unramifiedTwists_three F V hd).mp h
  obtain ⟨L,f,v,t,l,a,u,d,hgal,hdeg,hker⟩ := selfTwist_field F V hs hd μ hμ
  have hr : inertia F ≤ (inclusion F L).range := by rw [← hker]; exact fun g hg => hu g hg
  exact ⟨L,f,v,t,l,a,u,d,hgal,hdeg,cubic_unramified_of_inertia F L hdeg hr,
    induced_of_selfTwist F L hdeg V hs hi hd μ hker⟩

/-- Clifford theory in the other case, using the cyclic quotient of inertia. -/
theorem inertia_of_not_three (h : Nat.card (unramifiedTwists F V) ≠ 3) :
    irreducibleOnInertia F V := by
  refine ⟨fun L hL => ?_,hi.2⟩
  by_contra! hne
  obtain ⟨t,ht⟩ := (frobenius_degree F).1
  obtain ⟨μ,hμ,hu,he⟩ := CyclicRestriction.exists_self_twist V (inertia F)
    (finite_inertia_image F V hs) t (exists_zpow_mul_inertia F t ht) hi.1 L hL hne.1 hne.2
  exact h ((unramifiedTwists_three F V hd).mpr
    ⟨⟨μ,he⟩,fun eq => hμ (congrArg (fun χ : SelfTwist.X V => χ.val t) eq),hu⟩)

omit hs hi hd in
theorem permuted_of_induced (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [Module.Finite F L] [Algebra.IsSeparable F L] (hdeg : Module.finrank F L = 3)
    (ξ : ContinuousQuasiChar L) (i : V ≅ induced F L ξ) : SelfTwist.PermutedLines V := by
  let D := frame F L
  let f := FDRep.isoToLinearEquiv i.symm
  let e : Points F L ≃ Fin 3 := Fintype.equivFinOfCardEq
    ((card_embeddings_eq_finrank F L (overfield F L)).trans hdeg)
  let b := D.basis (lift L ξ)
  refine ⟨(b.map f).reindex e,fun g => ⟨(e.symm.trans (MulAction.toPermHom _ _ g)).trans e,?_⟩⟩
  intro x
  refine ⟨lift L ξ (D.cocycle g (e.symm x)),?_⟩
  simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply, MulAction.toPermHom_apply]
  rw [FDRep.Iso.conj_ρ i.symm]
  change f ((D.rep (lift L ξ)).ρ g (f.symm (f (b (e.symm x))))) = _
  rw [f.symm_apply_apply, show b = D.basis _ from rfl, D.rep_basis]
  exact map_smul f (lift L ξ (D.cocycle g (e.symm x)) : ℂ) (b (g • e.symm x))

variable [CharP (ResidueField F) 3] (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

/-- Wild irreducibility outside the unramified-cubic family. -/
theorem wild_of_not_three (h : Nat.card (unramifiedTwists F V) ≠ 3) :
    irreducibleOnWildInertia F V :=
  irreducible_wild_of_inertia F V hs (inertia_of_not_three F V hs hi hd h) 1
    (by rw [pow_one,hd]; exact (ringChar.eq _ 3).symm)

include hψ

/-- Lemma Weil-conductor-lowering for the actual Weil group and actual
smooth representations. The twist is a continuous character of the field. -/
theorem weil_conductor_lowering (h : Nat.card (unramifiedTwists F V) ≠ 3) :
    ∃ χ : ContinuousQuasiChar F,
      let R := twist V (lift F χ)
      smooth F R ∧ Irreducible F R ∧ irreducibleOnWildInertia F R ∧
      Module.finrank ℂ R = 3 ∧ 0 < swan F R ∧ ¬ 3 ∣ swan F R ∧
      twist R (lift F χ⁻¹) = V := by
  have hw := wild_of_not_three F V hs hi hd h
  obtain ⟨χ,hp,hcop⟩ := wild_lowering F V hs hw hd ψ hψ
  exact ⟨χ,smooth_twist F V χ hs, CubicWeil.irreducible_twist F V _ hi,
    irreducible_wild_twist F V hw _,hd,hp,hcop,by
      rw [twist_twist, ← lift_mul, mul_inv_cancel, lift_one, twist_one]⟩


/-- Proposition primitive-rank-one. Here the different exponent is given
by the derivative of the uniformizer polynomial, with its valuation
recorded for every uniformizer. -/
theorem primitive_rank_one (hp : ¬ SelfTwist.PermutedLines V) :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T)
      (M : Type) (_ : Field M) (_ : ValuativeRel M) (_ : TopologicalSpace M)
      (_ : IsNonarchimedeanLocalField M) (_ : Algebra T M) (_ : ValuativeExtension T M)
      (_ : Module.Finite T M) (_ : IsGalois T M) (ξ : LocalQuasiCharData M),
      (∃ k : ℕ, Module.finrank F T = 2^k) ∧ Module.finrank T M = 3 ∧ residueDegree T M = 1 ∧
      Nonempty (restrict F T V ≅ induced T M ξ.character) ∧
      irreducibleOnWildInertia T (induced T M ξ.character) ∧
      ∃ b : ℕ, 0 < b ∧ PrimeCyclicExtension.IsLowerBreak T M b ∧
        (∀ π : ringOfIntegers M, (ValuativeRel.valuation M).IsUniformizer (π:M) →
          ord M (Polynomial.aeval (π:M) (Polynomial.derivative (minpoly T (π:M)))) =
            ((2*(b:ℤ)+2:ℤ):WithTop ℤ)) ∧
        ramificationIndex F T * swan F V = ξ.conductor + (2*b+2) - 3 := by
  have h : Nat.card (unramifiedTwists F V) ≠ 3 := by
    intro he
    obtain ⟨L,_,_,_,_,_,_,_,_,hL,_,χ,⟨i⟩⟩ := unramified_induction F V hs hi hd he
    exact hp (permuted_of_induced F V L hL χ i)
  have hw := wild_of_not_three F V hs hi hd h
  obtain ⟨T,f,v,t,l,a,u,d,hgal,M,f',v',t',l',a',u',d',hgal',ξ,hk,hdeg,hres,i,hw',
      b,hb,hbr,hgt,hrel⟩ := wild_cyclic_conductor F V hs hw hd ψ hψ
  refine ⟨T,f,v,t,l,a,u,d,hgal,M,f',v',t',l',a',u',d',hgal',ξ,hk,hdeg,hres,i,hw',
    b,hb,hbr,?_,by omega⟩
  letI : CharP (ResidueField T) 3 :=
    CharP.of_ringHom_of_ne_zero (extensionResidueMap F T) 3 (by decide)
  have hcard : Nat.card (M ≃ₐ[T] M) = 3 := (IsGalois.card_aut_eq_finrank T M).trans hdeg
  haveI : Nontrivial (M ≃ₐ[T] M) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : M ≃ₐ[T] M)
  refine cubic_break_derivative T M hdeg b ⟨g,?_,hg⟩ ?_
  · have he : g ∈ lowerRamificationGroup T M (b:ℤ) := by rw [hbr.1]; exact Subgroup.mem_top _
    exact (mem_lowerRamificationGroup T M g _).mp he
  · intro y hy
    have hm : y ∈ lowerRamificationGroup T M ((b:ℤ)+1) := by
      apply (mem_lowerRamificationGroup T M y _).mpr
      exact_mod_cast hy
    rwa [hbr.2, Subgroup.mem_bot] at hm

end GL3LLC.LocalWeil
