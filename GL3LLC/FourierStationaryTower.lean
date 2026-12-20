import GL3LLC.FourierResidueInduction

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Stationary
open LocalWeil CubicInductionConstant Invariants LaurentEmbedding CategoryTheory
noncomputable section

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k⸨X⸩ L] [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]
  [Algebra.IsSeparable k⸨X⸩ L]

local notation "F" => k⸨X⸩

namespace Tower

/-- Equal-characteristic structure theorem in Laurent coordinates.
Choose the coefficient field and a uniformizer in L. On constants
the scalar map is f, and the source parameter has expansion T. -/
axiom coordinates (k : Type) [Field k] [Finite k] (L : Type)
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k⸨X⸩ L] [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L] :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (f : k →+* K)
      (T : K⸨X⸩) (hT : 0 < T.order) (e : K⸨X⸩ ≃+* L),
      Continuous e ∧ ∀ x, e (embed T hT (WittLift.map f x)) = algebraMap k⸨X⸩ L x

variable {K : Type} [Field K] [Finite K] (f : k →+* K)
  (T : K⸨X⸩) (hT : 0 < T.order) (e : K⸨X⸩ ≃+* L) (hc : Continuous e)

omit [Finite k] [Finite K] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L] in
theorem derivative (f : k →+* K) (T : K⸨X⸩) (hT : 0 < T.order) (e : K⸨X⸩ ≃+* L)
    (he : ∀ x, e (embed T hT (WittLift.map f x)) = algebraMap F L x) : LaurentSeries.derivative K T ≠ 0 := by
  letI : Algebra F K⸨X⸩ := (WittLift.map f).toAlgebra
  letI : Algebra K⸨X⸩ L := (e.toRingHom.comp (embed T hT).toRingHom).toAlgebra
  letI : IsScalarTower F K⸨X⸩ L := IsScalarTower.of_algebraMap_eq fun x => (he x).symm
  letI : Algebra.IsSeparable K⸨X⸩ L :=
    ⟨fun x => (Algebra.IsSeparable.isSeparable F x).tower_top K⸨X⸩⟩
  let j : Extension T hT →ₐ[K⸨X⸩] L :=
    { e.toRingHom.comp (Extension.identify T hT).symm.toRingHom with commutes' := fun _ => rfl }
  exact (Extension.separable_iff T hT).mp (Algebra.IsSeparable.of_algHom _ L j)

def line (χ : ContinuousQuasiChar L) : LocalQuasiCharData K⸨X⸩ :=
  canonicalLocalQuasiCharData _
    ⟨χ.toMonoidHom.comp (Units.map e.toRingHom.toMonoidHom),
      χ.continuous.comp (Units.continuous_map hc)⟩

/-- Ordinary transitivity of induction and functoriality under a
valued-field isomorphism. The commuting scalar maps are explicit. -/
axiom transitivity (f : k →+* K) (T : K⸨X⸩) (hT : 0 < T.order)
    (hd : LaurentSeries.derivative K T ≠ 0) (e : K⸨X⸩ ≃+* L) (hc : Continuous e)
    (he : ∀ x, e (embed T hT (WittLift.map f x)) = algebraMap F L x)
    (χ : ContinuousQuasiChar L) :
    Nonempty ((ind k L χ).val ≅
      (Residue.push f (substitutionObject T hT hd (line L e hc χ))).val)

theorem common_rank (hd : LaurentSeries.derivative K T ≠ 0)
    (χ η : LocalQuasiCharData K⸨X⸩) :
    Module.finrank ℂ (substitutionObject T hT hd χ).val =
      Module.finrank ℂ (substitutionObject T hT hd η).val := by
  letI := (Extension.separable_iff T hT).mpr hd
  let a : LocalQuasiCharData (Extension T hT) := χ
  let b : LocalQuasiCharData (Extension T hT) := η
  exact (induced_finrank K⸨X⸩ (Extension T hT) a.character).trans
    (induced_finrank K⸨X⸩ (Extension T hT) b.character).symm

end Tower

theorem induction_virtual (χ η : ContinuousQuasiChar L) :
    quotient ψ hψ (Multiplicative.ofAdd
      (virtualClass (ind k L χ) - virtualClass (ind k L η))) = 1 := by
  obtain ⟨K,_,_,f,T,hT,e,hc,he⟩ := Tower.coordinates k L
  letI : CharP K p := CharP.of_ringHom_of_ne_zero f p (Nat.Prime.ne_zero Fact.out)
  have hd := Tower.derivative L f T hT e he
  obtain ⟨i⟩ := Tower.transitivity L f T hT hd e hc he χ
  obtain ⟨j⟩ := Tower.transitivity L f T hT hd e hc he η
  rw [virtualClass_iso i,virtualClass_iso j,
    Residue.compatibility ψ hψ f _ _ (Tower.common_rank T hT hd _ _)]
  exact total_compatibility ψ hψ T hT hd _ _

include hψ in
theorem induction_compatibility (χ η : ContinuousQuasiChar L) :
    inducedPhi k ψ L χ / inducedPhi k ψ L η =
      numerical F (induced F L χ) (dt k ψ hψ) (atParameter k) /
        numerical F (induced F L η) (dt k ψ hψ) (atParameter k) := by
  have h := (quotient_diff ψ hψ (ind k L χ) (ind k L η)).mp (induction_virtual ψ hψ L χ η)
  have he := congrArg Units.val h
  rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val,
    Phi_induced ψ hψ,Phi_induced ψ hψ] at he
  exact he

end
end GL3LLC.Fourier.Stationary
