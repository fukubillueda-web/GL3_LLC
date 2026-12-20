import GL3LLC.SpecialParameter
import GL3LLC.WeilDeligneFactors

/-!
# Standard L-factor and correction determinant of a special parameter

For an unramified character the last coefficient is the entire
monodromy kernel. The other coefficients identify the quotient on
which the correction determinant is taken. In the ramified case the
inertia-fixed space vanishes.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open LocalWeil

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (χ : ContinuousQuasiChar F)

/-- A field character trivial on units. -/
def Unram : Prop := ∀ u ∈ unitGroup F, χ u = 1

open scoped Classical in
def characterL (π : Fˣ) (s : ℂ) : ℂ :=
  if Unram χ then (1 - (χ π : ℂ) * (residueCard F : ℂ) ^ (-s))⁻¹ else 1

open scoped Classical in
def characterCorrection (π : Fˣ) (m : ℕ) (s : ℂ) : ℂ :=
  if Unram χ then (-(χ π : ℂ)) ^ m * (residueCard F : ℂ) ^ ((m : ℂ) * (1/2-s)) else 1

variable (m : ℕ)

theorem special_fixed (hu : Unram χ) (v : Fin (m+1) → ℂ) :
    v ∈ inertiaFixed F (special χ m).rep := by
  intro g hg
  funext j
  rw [special_apply, specialValue_inertia χ m g hg, lift_apply,
    hu _ (recMap_mem_unitGroup_of_mem_inertia F g hg), Units.val_one, one_mul]

theorem special_no_fixed (hu : ¬ Unram χ) :
    Subsingleton (inertiaFixed F (special χ m).rep) := by
  unfold Unram at hu
  push Not at hu
  obtain ⟨u,hu,hχ⟩ := hu
  obtain ⟨g,rfl⟩ := (reciprocity F).1 u
  have hi := (mem_inertia_iff_recMap_mem_unitGroup F g).mpr hu
  have hz (v : inertiaFixed F (special χ m).rep) : v = 0 := by
    apply Subtype.ext
    funext j
    have h := congrFun (v.property g hi) j
    rw [special_apply, specialValue_inertia χ m g hi, lift_apply] at h
    change (v.val : Fin (m+1) → ℂ) j = 0
    by_contra hv
    exact hχ (Units.ext (mul_right_cancel₀ hv (h.trans (one_mul _).symm)))
  exact ⟨fun v w => (hz v).trans (hz w).symm⟩

/-- On the inertia-fixed kernel, retain the last coefficient. -/
def specialKernelEquiv (hu : Unram χ) : (special χ m).inertiaKernel ≃ₗ[ℂ] ℂ := by
  let f : (special χ m).inertiaKernel →ₗ[ℂ] ℂ :=
    { toFun := fun v => (v.val.val : Fin (m+1) → ℂ) (Fin.last m)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro v w h
    apply Subtype.ext
    apply Subtype.ext
    funext j
    cases j using Fin.lastCases with
    | last => exact h
    | cast i =>
      exact ((special_N_zero_iff χ m _).mp v.property i).trans
        ((special_N_zero_iff χ m _).mp w.property i).symm
  · intro z
    let v := Fin.snoc (α := fun _ : Fin (m+1) => ℂ) (fun _ => 0) z
    have h := (special_N_zero_iff χ m v).mpr (fun i => Fin.snoc_castSucc _ _ i)
    exact ⟨⟨⟨v, special_fixed χ m hu v⟩,h⟩,Fin.snoc_last (α := fun _ : Fin (m+1) => ℂ) z (fun _ => 0)⟩

/-- Forgetting the last coefficient identifies the quotient by the kernel
with the remaining coordinate space. -/
def specialQuotientEquiv (hu : Unram χ) :
    ((inertiaFixed F (special χ m).rep) ⧸ (special χ m).inertiaKernel) ≃ₗ[ℂ] (Fin m → ℂ) := by
  let p : inertiaFixed F (special χ m).rep →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun v i => (v.val : Fin (m+1) → ℂ) i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : (special χ m).inertiaKernel = LinearMap.ker p := by
    apply Submodule.ext
    intro v
    rw [Parameter.mem_inertiaKernel, special_N_zero_iff, LinearMap.mem_ker]
    exact funext_iff.symm
  have hs : Function.Surjective p := by
    intro u
    let v := Fin.snoc (α := fun _ : Fin (m+1) => ℂ) u 0
    exact ⟨⟨v,special_fixed χ m hu v⟩, funext (Fin.snoc_castSucc (α := fun _ : Fin (m+1) => ℂ) 0 u)⟩
  exact (Submodule.quotEquivOfEq _ _ he).trans (p.quotKerEquivOfSurjective hs)

theorem specialKernelEquiv_action (hu : Unram χ) (Φ : W F) (v : (special χ m).inertiaKernel) :
    specialKernelEquiv χ m hu ((special χ m).kernelAction Φ v) =
      specialValue χ m Φ (Fin.last m) * specialKernelEquiv χ m hu v := rfl

theorem specialQuotientEquiv_action (hu : Unram χ) (Φ : W F)
    (v : (inertiaFixed F (special χ m).rep) ⧸ (special χ m).inertiaKernel) (j : Fin m) :
    specialQuotientEquiv χ m hu ((special χ m).quotientAction Φ v) j =
      specialValue χ m Φ j.castSucc * specialQuotientEquiv χ m hu v j := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rfl

variable (Φ : W F) (hΦ : degree F Φ = 1) (s : ℂ)

include hΦ in
/-- Frobenius on the kernel contributes only its last weight. -/
theorem special_standardL :
    (special χ m).standardL Φ s = characterL χ (recMap F Φ) (s + (m : ℂ)/2) := by
  rw [Parameter.standardL, characterL]
  split_ifs with hu
  · let e := specialKernelEquiv χ m hu
    let c := (residueCard F : ℂ) ^ (-s)
    let d := specialValue χ m Φ (Fin.last m)
    have he : e.toLinearMap ∘ₗ (1 - c • (special χ m).kernelAction Φ) ∘ₗ e.symm.toLinearMap =
        (1 - c * d) • (1 : Module.End ℂ ℂ) := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
        Module.End.one_apply, LinearMap.smul_apply, map_sub, map_smul]
      rw [show e ((special χ m).kernelAction Φ (e.symm x)) = d * e (e.symm x) from
        specialKernelEquiv_action χ m hu Φ _, e.apply_symm_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [← LinearMap.det_conj _ e, he, LinearMap.det_smul, Module.finrank_self, pow_one,
      map_one, mul_one]
    unfold c d
    rw [specialValue_geometric χ m Φ hΦ, lift_apply, Fin.val_last, weight_last, neg_add,
      Complex.cpow_add _ _ (residue_ne_zero F)]
    ring_nf
  · haveI := special_no_fixed χ m hu
    rw [LinearMap.det_eq_one_of_subsingleton, inv_one]

include hΦ in
/-- The correction determinant uses precisely the weights outside the kernel. -/
theorem special_correction :
    (special χ m).correction Φ s = characterCorrection χ (recMap F Φ) m s := by
  rw [Parameter.correction, characterCorrection]
  split_ifs with hu
  · let e := specialQuotientEquiv χ m hu
    let c := -(residueCard F : ℂ) ^ (-s)
    have he : e.toLinearMap ∘ₗ (c • (special χ m).quotientAction Φ) ∘ₗ e.symm.toLinearMap =
        diagEnd (fun j : Fin m => c * specialValue χ m Φ j.castSucc) := by
      apply LinearMap.ext
      intro x
      funext j
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, map_smul,
        Pi.smul_apply, smul_eq_mul, diagEnd_apply]
      rw [show e ((special χ m).quotientAction Φ (e.symm x)) j =
        specialValue χ m Φ j.castSucc * e (e.symm x) j from
        specialQuotientEquiv_action χ m hu Φ _ j, e.apply_symm_apply, mul_assoc]
    rw [← LinearMap.det_conj _ e, he, diagEnd_det]
    simp only [specialValue_geometric χ m Φ hΦ, Fin.val_castSucc, lift_apply]
    exact correction_prod m _ _ s (residue_ne_zero F)
  · haveI := special_no_fixed χ m hu
    exact LinearMap.det_eq_one_of_subsingleton _

end
end GL3LLC.Full
