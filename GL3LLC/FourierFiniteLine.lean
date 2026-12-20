import GL3LLC.FourierParameter

/-!
# Finite inducing lines after removal of the unramified part

With residue degree one the same unramified character works for
every Laurent parameter. Finiteness of the representation passes
to the inducing line by evaluating on the identity coset.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil CategoryTheory MonomialInduction
noncomputable section

section General

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem unramified_quasiChar (μ : W F →* ℂˣ) (hu : unramified F μ) :
    ∃ ν : ContinuousQuasiChar F, lift F ν = μ ∧ ∀ u ∈ unitGroup F, ν u = 1 := by
  obtain ⟨ν,rfl⟩ := ((reciprocity F).2 μ).mp ⟨∅,hu⟩
  refine ⟨ν,rfl,fun u hu' => ?_⟩
  obtain ⟨g,rfl⟩ := (reciprocity F).1 u
  exact hu g ((mem_inertia_iff_recMap_mem_unitGroup F g).mpr hu')

theorem finite_iso (V R : FDRep ℂ (W F)) (i : V ≅ R) (hf : Set.Finite (Set.range V.ρ)) :
    Set.Finite (Set.range R.ρ) := by
  refine (hf.image (FDRep.isoToLinearEquiv i).conj).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨V.ρ g,Set.mem_range_self g,(FDRep.Iso.conj_ρ i g).symm⟩

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [Algebra.IsSeparable F E]

theorem finite_inducing_line (χ : ContinuousQuasiChar E)
    (hf : Set.Finite (Set.range (induced F E χ).ρ)) : Set.Finite (Set.range χ) := by
  let D := frame F E
  let b := D.basis (lift E χ)
  change Set.Finite (Set.range (D.rep (lift E χ)).ρ) at hf
  apply (Set.finite_image_iff Units.val_injective.injOn).mp
  refine (hf.image fun f => b.repr (f (b D.x)) D.x).subset ?_
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  obtain ⟨g,rfl⟩ := (reciprocity E).1 u
  refine ⟨_,Set.mem_range_self (D.i g),?_⟩
  change b.repr ((D.rep (lift E χ)).ρ (D.i g) (D.basis _ D.x)) D.x = _
  rw [D.rep_basis,D.cocycle_i_x,D.i_smul_x,lift_apply,map_smul]
  simp [b]

end General

open LaurentEmbedding LaurentEmbedding.Extension

variable {k : Type} [Field k] [Finite k] (T : k⸨X⸩) (hT : 0 < T.order)
  [Algebra.IsSeparable k⸨X⸩ (Extension T hT)]

omit [Algebra.IsSeparable k⸨X⸩ (Extension T hT)] in
/-- Equality on all units of a totally ramified Laurent extension,
including elements of nonzero valuation. -/
theorem unramified_norm (ν : ContinuousQuasiChar k⸨X⸩)
    (hν : ∀ u ∈ unitGroup k⸨X⸩, ν u = 1) :
    (ν.compNorm : ContinuousQuasiChar (Extension T hT)) = ν := by
  apply ContinuousMonoidHom.ext
  intro u
  let x : k⸨X⸩ˣ := u
  let y := normUnits k⸨X⸩ (Extension T hT) u
  have he : ord k⸨X⸩ (y:k⸨X⸩) = ord k⸨X⸩ (x:k⸨X⸩) := by
    unfold y
    rw [coe_normUnits,norm_apply,ord_norm,residue,one_nsmul]
    rfl
  have hd : y / x ∈ unitGroup k⸨X⸩ := by
    rw [mem_unitGroup_iff_ord_eq_zero,Units.val_div_eq_div_val,ord_div,he]
    rw [WittPolar.ord_laurent x.ne_zero]
    change (↑((x:k⸨X⸩).order - (x:k⸨X⸩).order) : WithTop ℤ) = 0
    rw [sub_self,WithTop.coe_zero]
  have hh := hν _ hd
  rw [map_div,div_eq_one] at hh
  exact hh

theorem unramified_induction (χ ν : ContinuousQuasiChar k⸨X⸩)
    (hν : ∀ u ∈ unitGroup k⸨X⸩, ν u = 1) :
    Nonempty (twist (induced k⸨X⸩ (Extension T hT) χ) (lift _ ν) ≅
      induced k⸨X⸩ (Extension T hT) (χ * ν)) := by
  let x : ContinuousQuasiChar (Extension T hT) := χ
  have h := twist_induced k⸨X⸩ (Extension T hT) x ν
  rw [unramified_norm T hT ν hν] at h
  exact h


variable [CharP k 3] (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ)
  (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : WittPolar.sw Γ = m)

/-- A single unramified twist which makes both the induction
and the inducing line finite. -/
theorem finite_input (hΓ : WittPolar.sw Γ = m) :
    let V := input m hp c Γ
    let h := input_properties m hp c Γ hΓ
    let μ := normalize k V h.1 h.2.1
    ∃ ν : ContinuousQuasiChar k⸨X⸩, lift k⸨X⸩ ν = μ ∧
      (∀ u ∈ unitGroup k⸨X⸩, ν u = 1) ∧
      Set.Finite (Set.range (Γ * ν)) ∧
      Nonempty (twist V μ ≅ input m hp c (Γ * ν)) := by
  intro V h μ
  obtain ⟨hu,_,hf⟩ := normalize_spec k V h.1 h.2.1
  obtain ⟨ν,hν,hu'⟩ := unramified_quasiChar _ μ hu
  letI := tame_separable m c hp
  have he : Nonempty (twist V μ ≅ input m hp c (Γ * ν)) := by
    rw [← hν]
    exact unramified_induction _ (tameParameter_pos m c hp) Γ ν hu'
  obtain ⟨i⟩ := he
  have hfin := finite_iso _ _ _ i hf
  let χ : ContinuousQuasiChar (TameExtension m c hp) := Γ * ν
  exact ⟨ν,hν,hu',finite_inducing_line k⸨X⸩ (TameExtension m c hp) χ hfin,⟨i⟩⟩

end
end GL3LLC.Fourier
