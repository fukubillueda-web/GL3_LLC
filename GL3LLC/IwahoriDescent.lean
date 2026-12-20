import GL3LLC.IwahoriInduction
import GL3LLC.IwahoriIntermediateType

/-!
# Descent of the inducing type to the finite quotient

The central uniformizer fixes the inducing space since it fixes the
ambient representation. The next congruence subgroup fixes one nonzero
vector, hence fixes the whole irreducible space by normality.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet IwahoriUnits Section17Supercuspidal Section17ClassicalDepth
  VectorInduction FiniteIrreducible CubicResidueData

noncomputable section

theorem normal_fixed {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (Λ : Representation ℂ G W) (hirr : Λ.IsIrreducible)
    (H : Subgroup G) [hH : H.Normal] (v : W) (hv : v ≠ 0)
    (hfix : ∀ h ∈ H, Λ h v = v) : H ≤ Λ.ker := by
  let D : Submodule ℂ W :=
    { carrier := {x | ∀ h ∈ H, Λ h x = x}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := by intro x y hx hy h hh; rw [map_add,hx h hh,hy h hh]
      smul_mem' := by intro c x hx h hh; rw [map_smul,hx h hh] }
  have hd : D = ⊤ := by
    apply ((irreducible_criterion Λ).mp hirr).2 D _ ((Submodule.ne_bot_iff D).mpr ⟨v,hfix,hv⟩)
    intro k x hx h hh
    have hi := hx _ (hH.conj_mem _ hh k⁻¹)
    simpa only [inv_inv,← Module.End.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel,one_mul]
      using congrArg (Λ k) hi
  intro h hh
  apply LinearMap.ext
  intro x
  exact (show x ∈ D by rw [hd]; exact Submodule.mem_top) h hh

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π : F) = 1)
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 F) V)
  (hρ : IsSupercuspidal ρ) (hsw : swanConductor F ρ = m)
  (hz : ∀ v, ρ (scalars F π) v = v)

include hz in
theorem scalar_on_type {W : Type} [AddCommGroup W] [Module ℂ W]
    (Λ : Representation ℂ (K F) W) (hi : IsInduced (K F) Λ ρ) :
    scalarK F π ∈ Λ.ker := by
  obtain ⟨e,he⟩ := hi
  apply LinearMap.ext; intro w
  obtain ⟨v,hv⟩ := e.surjective (includeOne (K F) Λ w)
  have ht := he (scalarK F π).val v
  rw [show (scalarK F π).val = scalars F π from rfl,hz,hv] at ht
  apply includeOne_injective (K F) Λ
  rw [includeOne_comm]
  exact ht.symm

include hp hchar hρ hsw hz in
theorem exists_regular_type :
    ∃ A : Irrep (Kbar π m),
      Regular (Hbar π m hm) (regularChars π hπ m hm (basePsi F ψ hψ)) A.cls ∧
      A.cls.dim = (residueCard F - 1)^2 * residueCard F ^ (m-1) ∧
      IsInduced (K F) (inflate π m A) ρ := by
  obtain ⟨W,hW,hM,hfin,Λ,hi,hd,a,v,hv,he⟩ :=
    exists_intermediate π hπ m hm hp ψ hψ hchar ρ hρ hsw
  have hirr := irreducible_of_induced _ _ _ hρ.irreducible hi
  have hker : denominator π m ≤ Λ.ker := by
    refine sup_le (Subgroup.zpowers_le.mpr (scalar_on_type π ρ hz Λ hi))
      (normal_fixed Λ hirr _ v hv ?_)
    intro k hk
    have hk' : k.val ∈ U F ((m:ℤ)+1) (by omega) := hk
    let x : U F (m:ℤ) (by exact_mod_cast hm) := ⟨k.val, U_antitone F _ _ (by omega) hk'⟩
    have eq := he x
    rw [gradedChar_trivial π hπ _ _ _ a x hk',Units.val_one,one_smul] at eq
    exact eq
  let Ω : Representation ℂ (Kbar π m) W := QuotientGroup.lift _ Λ hker
  have hΩ : Ω.IsIrreducible :=
    (irreducible_quotient Ω _ (project_surjective π m)).mp hirr
  let A : Irrep (Kbar π m) := { space := W, rep := Ω, irr := hΩ }
  exact ⟨A,(regular_vector_iff π hπ m hm _ A).mpr ⟨a,v,hv,he⟩,hd,hi⟩

end
end GL3LLC.IwahoriNormalizer
