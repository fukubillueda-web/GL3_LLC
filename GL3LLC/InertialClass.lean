import GL3LLC.FourierFiniteLine

/-!
# Isomorphism on inertia and unramified twists

For an irreducible restriction to inertia, a linear isomorphism
intertwining inertia spans the entire intertwining space. The Weil
group action on this line gives the required unramified character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory FiniteGaloisRepresentations

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- Isomorphism of the restrictions to inertia. -/
def InertiaIso (V V' : FDRep ℂ (W F)) : Prop :=
  ∃ e : V ≃ₗ[ℂ] V', ∀ g ∈ inertia F, ∀ v, e (V.ρ g v) = V'.ρ g (e v)

namespace InertiaIso

@[refl] theorem refl (V : FDRep ℂ (W F)) : InertiaIso F V V :=
  ⟨LinearEquiv.refl ℂ V, fun _ _ _ => rfl⟩

variable {F} {V V' V'' : FDRep ℂ (W F)}

@[symm] theorem symm (h : InertiaIso F V V') : InertiaIso F V' V := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g hg v => ?_⟩
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, he g hg, LinearEquiv.apply_symm_apply]

theorem trans (h : InertiaIso F V V') (h' : InertiaIso F V' V'') :
    InertiaIso F V V'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun g hg v => ?_⟩
  rw [LinearEquiv.trans_apply, he g hg, he' g hg, LinearEquiv.trans_apply]

variable (F)

theorem of_iso (i : V ≅ V') : InertiaIso F V V' := by
  refine ⟨FDRep.isoToLinearEquiv i, fun g _ v => ?_⟩
  rw [FDRep.Iso.conj_ρ i]
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem twist (V : FDRep ℂ (W F)) (μ : W F →* ℂˣ) (hu : unramified F μ) :
    InertiaIso F V (MonomialInduction.twist V μ) := by
  refine ⟨LinearEquiv.refl ℂ V, fun g hg v => ?_⟩
  change V.ρ g v = (μ g : ℂ) • V.ρ g v
  rw [hu g hg, Units.val_one, one_smul]

/-- Schur's lemma on inertia, expressed relative to a chosen invertible intertwiner. -/
private theorem scalar_intertwiner (hi : irreducibleOnInertia F V) (e : V ≃ₗ[ℂ] V')
    (he : ∀ g ∈ inertia F, ∀ v, e (V.ρ g v) = V'.ρ g (e v)) (T : V →ₗ[ℂ] V')
    (hT : ∀ g ∈ inertia F, ∀ v, T (V.ρ g v) = V'.ρ g (T v)) :
    ∃ c : ℂ, T = c • e.toLinearMap := by
  let I := resRep (inertia F).subtype V
  letI : Nontrivial V := Module.finrank_pos_iff.mp hi.2
  letI : Nontrivial I := inferInstanceAs (Nontrivial V)
  let A : Module.End ℂ V := e.symm.toLinearMap.comp T
  have hA (g : inertia F) : A * V.ρ g.val = V.ρ g.val * A := by
    ext v
    apply e.injective
    change e (e.symm (T (V.ρ g.val v))) = e (V.ρ g.val (e.symm (T v)))
    rw [he _ g.property, hT _ g.property, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := CyclicRestriction.scalar_of_commuting I
    (fun U hU => hi.1 U fun g hg v hv => hU ⟨g,hg⟩ v hv) A hA
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have h : e.symm (T v) = c • v := DFunLike.congr_fun hc v
  exact (e.symm_apply_eq.mp h).trans (map_smul e c v)

variable {F}

/-- The Weil action on the inertia intertwining line gives the
unramified character, with the original intertwiner as isomorphism. -/
theorem exists_twist (h : InertiaIso F V V') (hi : irreducibleOnInertia F V) :
    ∃ μ : W F →* ℂˣ, unramified F μ ∧ Nonempty (MonomialInduction.twist V μ ≅ V') := by
  obtain ⟨e, he⟩ := h
  let R : Representation ℂ (W F) (V →ₗ[ℂ] V') := Representation.linHom V.ρ V'.ρ
  have hf : e.toLinearMap ∈ Representation.invariants (R.comp (inertia F).subtype) := by
    intro g
    ext v
    change V'.ρ g.val (e (V.ρ g.val⁻¹ v)) = e v
    rw [← he _ g.property, Representation.self_inv_apply]
  have hs (g : W F) : ∃ c : ℂ, R g e.toLinearMap = c • e.toLinearMap := by
    apply scalar_intertwiner F hi e he
    have ht : R g e.toLinearMap ∈ Representation.invariants (R.comp (inertia F).subtype) :=
      Representation.le_comap_invariants R (inertia F) g hf
    intro i hi' v
    let T := R g e.toLinearMap
    have ht' : V'.ρ i (T (V.ρ i⁻¹ (V.ρ i v))) = T (V.ρ i v) :=
      DFunLike.congr_fun (ht ⟨i, hi'⟩) (V.ρ i v)
    rw [Representation.inv_self_apply] at ht'
    exact ht'.symm
  choose c hc using hs
  letI : Nontrivial V := Module.finrank_pos_iff.mp hi.2
  have hn : e.toLinearMap ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    intro h0
    apply hv
    apply e.injective
    rw [map_zero]
    exact DFunLike.congr_fun h0 v
  let μ : W F →* ℂˣ := MonoidHom.toHomUnits
    { toFun := c
      map_one' := by
        apply smul_left_injective ℂ hn
        change c 1 • e.toLinearMap = (1 : ℂ) • e.toLinearMap
        rw [← hc, map_one, Module.End.one_apply, one_smul]
      map_mul' := by
        intro g k
        apply smul_left_injective ℂ hn
        change c (g*k) • e.toLinearMap = (c g * c k) • e.toLinearMap
        rw [← hc, map_mul, Module.End.mul_apply, hc, map_smul, hc, smul_smul, mul_comm] }
  refine ⟨μ, fun i hi' => Units.ext ?_, ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩⟩
  · apply smul_left_injective ℂ hn
    change c i • e.toLinearMap = (1 : ℂ) • e.toLinearMap
    rw [← hc, one_smul]
    exact hf ⟨i, hi'⟩
  · ext : 1
    change e.toLinearMap.comp ((c g) • V.ρ g) = (V'.ρ g).comp e.toLinearMap
    ext v
    have h : V'.ρ g (e (V.ρ g⁻¹ (V.ρ g v))) = c g • e (V.ρ g v) :=
      DFunLike.congr_fun (hc g) (V.ρ g v)
    rw [Representation.inv_self_apply] at h
    exact (map_smul e (c g) (V.ρ g v)).trans h.symm

variable (F V V')

/-- For an irreducible restriction, the inertial class is exactly the
orbit under unramified twists from the local multiplicative group. -/
theorem iff_twist (hi : irreducibleOnInertia F V) :
    InertiaIso F V V' ↔ ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧
      Nonempty (MonomialInduction.twist V (lift F ν) ≅ V') := by
  constructor
  · intro h
    obtain ⟨μ, hu, he⟩ := h.exists_twist hi
    obtain ⟨ν, rfl, hν⟩ := Fourier.unramified_quasiChar F μ hu
    exact ⟨ν, hν, he⟩
  · rintro ⟨ν, hν, ⟨i⟩⟩
    refine (twist F V (lift F ν) ?_).trans (of_iso F i)
    intro g hg
    exact hν _ ((mem_inertia_iff_recMap_mem_unitGroup F g).mp hg)

end InertiaIso

end GL3LLC.LocalWeil
