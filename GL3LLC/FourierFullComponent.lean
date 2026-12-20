import GL3LLC.FourierNearbyCycles

/-!
# Comparison on a full affine component

Compose the sheet inclusion and projection with the maps for the
entire finite direct image. The dimension test forces stability.
We keep the action on the translated AS coordinate until the last
step, so the comparison does not discard the extracted base lines.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier Polynomial
namespace GL3LLC.Fourier.Component
open WittPolar LaurentEmbedding TamePower Quartic CategoryTheory
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L]
  [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]

variable (S : Cover k) (τ : ContinuousQuasiChar k⸨X⸩)
  (D : Frame L) (i : L →ₐ[k⸨X⸩] Ω k) (A : Sheet L)

open LocalWeil Classical
variable [CharP (ResidueField L) 3]

def inject : D.reduction.compact 1 →ₗ[ℂ] nearby S τ :=
  (window S τ D i).extend.comp (factors S τ D i A).into

def read : nearby S τ →ₗ[ℂ] D.reduction.ordinary :=
  (factors S τ D i A).out.comp (window S τ D i).read

variable (hs : S.defined) (ht : QuasiCharTrivialOnUnitFiltration _ τ 1)
  (hd : D.good) (hf : D.fits S A)

include hs ht hd hf in
theorem composite :
    (read S τ D i A).comp (inject S τ D i A) = D.reduction.can := by
  unfold read inject
  rw [LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ (window S τ D i).read,
    adjunction S τ D i hs ht hd]
  exact direct_sum S τ D i A hs ht hd (D.summand S A hs hf)

include hs ht hd in
theorem disjoint_translate (g : W k⸨X⸩)
    (he : Disjoint (g.val '' D.tube i) (D.tube i)) :
    (read S τ D i A).comp (((nearby S τ).ρ g).comp (inject S τ D i A)) = 0 := by
  unfold read inject
  rw [LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ ((nearby S τ).ρ g),
    ← LinearMap.comp_assoc _ _ (window S τ D i).read,
    empty_support S τ D i hs ht hd g (D.separate i hd g he),
    LinearMap.zero_comp,LinearMap.comp_zero]

include hs ht hd hf in
theorem intertwining (g : W k⸨X⸩) (hg : D.Stable i g) (ha : D.Preserves i A g hg) :
    ((nearby S τ).ρ g).comp (inject S τ D i A) =
      (inject S τ D i A).comp (transport τ D i g (D.shift i A g hg)) := by
  have hm := D.same_chart i hd g hg
  have he := D.extends_action S i A g hg hd hf ha
  have hv := D.action_on_cover i hd hf g hg ha
  unfold inject
  rw [← LinearMap.comp_assoc,extend_natural S τ D i hs ht hd g hm,
    LinearMap.comp_assoc,summand_natural S τ D i A hs ht hd (D.summand S A hs hf) g hg hm ha
      (Frame.constant_root _) he hv,
    LinearMap.comp_assoc]

variable {R : FDRep ℂ (W k⸨X⸩)} {d : ℕ}
  (hR : S.presents τ R) (hr : Module.finrank ℂ R = d) (hc : D.reduction.Clean d)

include hR hr hd hf hc in
theorem full_component :
    Function.Bijective (inject S τ D i A) ∧ Function.Bijective (read S τ D i A) := by
  obtain ⟨f⟩ := finite_projection S τ hR (as_line _)
  exact bijective _ _ _ (composite S τ D i A hR.1 hR.2.1 hd hf) hc.1
    ((FDRep.isoToLinearEquiv f).finrank_eq.trans (hr.trans hc.2.symm))

include hR hr hd hf hc in
theorem stable_component (hp : 0 < d) (g : W k⸨X⸩) : D.Stable i g := by
  obtain ⟨hj,hp'⟩ := full_component S τ D i A hd hf hR hr hc
  have hn := stable (nearby S τ) _ _ hj hp' (hc.2.symm ▸ hp) g
  exact (disk_dichotomy k⸨X⸩ g.val (i D.b) (i D.r) ((map_ne_zero i).mpr hd.1)).resolve_right
    (fun he => hn (disjoint_translate S τ D i A hR.1 hR.2.1 hd g he))

include hR hr hd hf hc in
/-- Equality of the AS translations on the common stabilizer suffices.
The base character, the tame line on y and the residual polynomial are
specified once by the frame and τ. -/
theorem comparison (hp : 0 < d) (T : Cover k) (B : Sheet L) (hB : D.fits T B)
    {U : FDRep ℂ (W k⸨X⸩)} (hU : T.presents τ U) (hu : Module.finrank ℂ U = d)
    (he : ∀ (g : W k⸨X⸩) (hg : D.Stable i g),
      D.Preserves i A g hg ∧ D.Preserves i B g hg ∧ D.shift i A g hg = D.shift i B g hg) :
    Nonempty (R ≅ U) := by
  obtain ⟨f⟩ := finite_projection S τ hR (as_line _)
  obtain ⟨j⟩ := finite_projection T τ hU (as_line _)
  have h : Nonempty (nearby S τ ≅ nearby T τ) := by
    apply equivariant _ _ (inject S τ D i A) (inject T τ D i B)
      (full_component S τ D i A hd hf hR hr hc).1
      (full_component T τ D i B hd hB hU hu hc).1 (LinearEquiv.refl ℂ _)
    intro g
    have hg := stable_component S τ D i A hd hf hR hr hc hp g
    obtain ⟨h₁,h₂,h₃⟩ := he g hg
    refine ⟨_,_,intertwining S τ D i A hR.1 hR.2.1 hd hf g hg h₁,
      intertwining T τ D i B hU.1 hU.2.1 hd hB g hg h₂,?_⟩
    rw [h₃]
    rfl
  obtain ⟨e⟩ := h
  exact ⟨f.symm ≪≫ e ≪≫ j⟩

end
end GL3LLC.Fourier.Component
