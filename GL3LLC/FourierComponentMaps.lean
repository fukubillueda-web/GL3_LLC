import GL3LLC.FourierParameter

/-!
# Component maps for local Fourier cohomology

The compact-support comparison supplies a retraction. Vanishing of
the cross-composites splits the sum of disjoint contributions. If one
component has full dimension, none of its translates can be disjoint.
An equivariant comparison of two full components then identifies the
ambient representations.
-/

namespace GL3LLC.Fourier.Component

open CategoryTheory

noncomputable section

variable {C C' D D' : Type} [AddCommGroup C] [Module ℂ C]
  [AddCommGroup C'] [Module ℂ C'] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup D'] [Module ℂ D']

section Splitting

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (i : C →ₗ[ℂ] V) (r : V →ₗ[ℂ] D) (can : C →ₗ[ℂ] D)
  (h : r.comp i = can) (hc : Function.Bijective can)

include h hc in
/-- Composing restriction with the inverse of the compact-support
comparison gives a retraction of the component map. -/
theorem splitting :
    ∃ p : V →ₗ[ℂ] C, p.comp i = LinearMap.id := by
  let e := LinearEquiv.ofBijective can hc
  refine ⟨e.symm.toLinearMap.comp r, ?_⟩
  rw [LinearMap.comp_assoc, h]
  exact LinearMap.ext fun x => e.symm_apply_apply x

include h hc in
/-- If the component fills the ambient dimension, both maps are isomorphisms. -/
theorem bijective [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]
    (hd : Module.finrank ℂ V = Module.finrank ℂ C) :
    Function.Bijective i ∧ Function.Bijective r := by
  obtain ⟨p, hp⟩ := splitting i r can h hc
  have hi := LinearMap.injective_of_comp_eq_id i p hp
  have hb : Function.Bijective i :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).mp hi⟩
  refine ⟨hb, (Function.Bijective.of_comp_iff r hb).mp ?_⟩
  change Function.Bijective (r.comp i)
  rwa [h]

variable (j : C' →ₗ[ℂ] V) (s : V →ₗ[ℂ] D') (can' : C' →ₗ[ℂ] D')
    (h' : s.comp j = can') (hc' : Function.Bijective can')
    (hrj : r.comp j = 0) (hsi : s.comp i = 0)

include h hc h' hc' hrj hsi in
/-- The disjoint components give a split inclusion from the direct sum. -/
theorem split_sum :
    ∃ p : V →ₗ[ℂ] (C × C'), p.comp (i.coprod j) = LinearMap.id := by
  apply splitting (i.coprod j) (r.prod s) (can.prodMap can')
  · apply LinearMap.ext
    rintro ⟨x, y⟩
    change (r (i x + j y), s (i x + j y)) = (can x, can' y)
    rw [map_add, map_add, ← LinearMap.comp_apply, h, ← LinearMap.comp_apply, hrj,
      ← LinearMap.comp_apply, hsi, ← LinearMap.comp_apply, h']
    simp
  exact ((LinearEquiv.ofBijective can hc).prodCongr
    (LinearEquiv.ofBijective can' hc')).bijective

include h hc h' hc' hrj hsi in
theorem disjoint_bound [FiniteDimensional ℂ C] [FiniteDimensional ℂ C']
    [FiniteDimensional ℂ V] :
    Module.finrank ℂ C + Module.finrank ℂ C' ≤ Module.finrank ℂ V := by
  obtain ⟨p, hp⟩ := split_sum i r can h hc j s can' h' hc' hrj hsi
  rw [← Module.finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective
    (LinearMap.injective_of_comp_eq_id _ p hp)

end Splitting

/-- The same splitting works for a finite family of pairwise disjoint
components, whose source and target spaces may have different dimensions. -/
theorem split_family {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {A B : ι → Type} [∀ t, AddCommGroup (A t)] [∀ t, Module ℂ (A t)]
    [∀ t, AddCommGroup (B t)] [∀ t, Module ℂ (B t)]
    (i : ∀ t, A t →ₗ[ℂ] V) (r : ∀ t, V →ₗ[ℂ] B t)
    (can : ∀ t, A t →ₗ[ℂ] B t) (h : ∀ t, (r t).comp (i t) = can t)
    (hc : ∀ t, Function.Bijective (can t)) (hz : ∀ t u, t ≠ u → (r t).comp (i u) = 0) :
    ∃ p : V →ₗ[ℂ] (∀ t, A t), p.comp (LinearMap.lsum ℂ A ℂ i) = LinearMap.id := by
  let e := fun t => LinearEquiv.ofBijective (can t) (hc t)
  refine ⟨LinearMap.pi (fun t => (e t).symm.toLinearMap.comp (r t)), ?_⟩
  apply LinearMap.ext
  intro v
  funext t
  rw [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.lsum_apply, LinearMap.sum_apply, map_sum, Finset.sum_eq_single t]
  · rw [LinearMap.comp_apply, ← LinearMap.comp_apply (r t) (i t), h]
    exact (e t).symm_apply_apply _
  · intro u _ hne
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (r t) (i u), hz t u hne.symm,
      LinearMap.zero_apply]
  simp

section Equivariance

variable {G : Type} [Group G] (V U : FDRep ℂ G)

/-- A translate of a full component has nonzero composite with
restriction. This excludes disjoint translates in a positive dimension. -/
theorem stable [FiniteDimensional ℂ C] (i : C →ₗ[ℂ] V) (r : V →ₗ[ℂ] D)
    (hi : Function.Bijective i) (hr : Function.Bijective r)
    (hd : 0 < Module.finrank ℂ C) (g : G) :
    r.comp ((V.ρ g).comp i) ≠ 0 := by
  have hg := (Module.End.isUnit_iff (V.ρ g)).mp ((Group.isUnit g).map V.ρ)
  have hinj : Function.Injective (r.comp ((V.ρ g).comp i)) :=
    (hr.comp (hg.comp hi)).injective
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hd
  intro hz
  exact hx (hinj (by rw [hz]; rfl))

/-- Transport the component identification to the whole representations.
Only the three functoriality squares for each group element are required. -/
theorem equivariant (i : C →ₗ[ℂ] V) (j : C' →ₗ[ℂ] U)
    (hi : Function.Bijective i) (hj : Function.Bijective j) (e : C ≃ₗ[ℂ] C')
    (h : ∀ g : G, ∃ (a : C →ₗ[ℂ] C) (b : C' →ₗ[ℂ] C'),
      (V.ρ g).comp i = i.comp a ∧ (U.ρ g).comp j = j.comp b ∧
        b.comp e.toLinearMap = e.toLinearMap.comp a) :
    Nonempty (V ≅ U) := by
  let T := (LinearEquiv.ofBijective i hi).symm.trans
    (e.trans (LinearEquiv.ofBijective j hj))
  have ht (x : C) : T (i x) = j (e x) := by
    exact congrArg (fun y => j (e y)) ((LinearEquiv.ofBijective i hi).symm_apply_apply x)
  refine ⟨Action.mkIso T.toFGModuleCatIso (fun g => ?_)⟩
  obtain ⟨a, b, ha, hb, he⟩ := h g
  ext : 1
  change T.toLinearMap.comp (V.ρ g) = (U.ρ g).comp T.toLinearMap
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := hi.surjective v
  change T (V.ρ g (i x)) = U.ρ g (T (i x))
  rw [ht, ← LinearMap.comp_apply (V.ρ g), ha, LinearMap.comp_apply, ht,
    ← LinearMap.comp_apply (U.ρ g), hb, LinearMap.comp_apply]
  exact congrArg j (LinearMap.congr_fun he x).symm

end Equivariance

end

end GL3LLC.Fourier.Component
