import GL3LLC.BoundaryBaseUnits
import GL3LLC.BoundaryCharacterLifting

/-!
# Lifting a corrected principal character between cubic parameters

Conjugation between the two bases fixes scalar matrices. Thus on the
base principal units the transported simple character agrees with the
original field character. A correction trivial on these units preserves
that agreement, which is the intersection condition for extension.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic GodementJacquet CubicResidueData

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)

local notation "ιA" => Units.map (RingHom.toMonoidHom (algebraMap F A.E))
local notation "ιD" => Units.map (RingHom.toMonoidHom (algebraMap F D.E))

/-- The simple character on the principal field units, multiplied by the
chosen field correction. -/
noncomputable def principalProduct (k : ContinuousQuasiChar A.E) :
    unitFiltration A.E 1 →* ℂˣ :=
  let e := (A.unitEmb.comp (unitFiltration A.E 1).subtype).codRestrict A.H
    (fun u => principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer m u.val u.property)
  (A.θ.comp e) * (k.toMonoidHom.comp (unitFiltration A.E 1).subtype)

theorem principalProduct_apply (k : ContinuousQuasiChar A.E) (u : unitFiltration A.E 1) :
    A.principalProduct k u = A.PrincipalValue u.val u.property * k u.val := rfl

private theorem scalar_principal (t : Fˣ) (ht : t ∈ unitFiltration F 1) :
    ιA t ∈ unitFiltration A.E 1 := by
  have h : (t : F) - 1 ∈ lattice F 1 :=
    (mem_unitFiltration_succ_iff_sub_mem_lattice F 0 t).mp ht
  apply (mem_unitFiltration_succ_iff_sub_mem_lattice A.E 0 _).mpr
  change algebraMap F A.E (t : F) - 1 ∈ lattice A.E 1
  rw [← map_one (algebraMap F A.E), ← map_sub, mem_lattice, ord_algebraMap,
    ramification_three F A.E A.degree A.res]
  refine le_trans ?_ (nsmul_le_nsmul_right ((mem_lattice F).mp h) 3)
  rw [← WithTop.coe_nsmul, WithTop.coe_le_coe]
  norm_num

variable (g : Group3 F) (hAD : A.SameAt D g)
  (ξ : ContinuousQuasiChar A.E)
  (hξ : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ)
  (k : ContinuousQuasiChar D.E)
  (hk : ∀ t ∈ unitFiltration F 1, k (Units.map (algebraMap F D.E).toMonoidHom t) = 1)

include hAD hξ hk

/-- Both embeddings send a base unit to the same scalar matrix, even
after the prescribed change of coordinates. -/
theorem principalProduct_base (t : Fˣ) (ht : t ∈ unitFiltration F 1)
    (hD : ιD t ∈ unitFiltration D.E 1) :
    D.principalProduct k ⟨ιD t, hD⟩ = ξ (ιA t) := by
  have hA := A.scalar_principal t ht
  have hu := principal_mem_simple F D.E D.degree D.res D.pi D.uniformizer m _ hD
  have he : g * D.unitEmb (ιD t) * g⁻¹ = A.unitEmb (ιA t) := by
    apply Units.ext
    change g.val * D.embed (algebraMap F D.E (t : F)) * (g⁻¹).val =
      A.embed (algebraMap F A.E (t : F))
    rw [← D.embedAt_apply g, AlgHom.commutes, AlgHom.commutes]
  change D.PrincipalValue (ιD t) hD * k (ιD t) = _
  rw [hk t ht, mul_one, hξ _ hA]
  exact (hAD.2.2 _ hu ((hAD.2.1 _).mp hu)).trans (congrArg A.θ (Subtype.ext he))

/-- Lift the corrected principal character to the second field with
prescribed scalar restriction and prescribed value on the parameter. -/
theorem lift_principalProduct (hp : ¬ 3 ∣ m) (γ : D.Eˣ)
    (hγ : ord D.E (γ : D.E) = ((-(m : ℤ)) : WithTop ℤ)) (h : ℕ)
    (htriv : ∀ u : unitFiltration D.E 1, u.val ∈ unitFiltration D.E (h+1) →
      D.principalProduct k u = 1)
    (n : Fˣ) (hn : γ ^ 3 / ιD n ∈ unitFiltration D.E 1)
    (z : ℂˣ) (hz : z ^ 3 = ξ (ιA n) * D.principalProduct k ⟨_, hn⟩) :
    ∃! χ : ContinuousQuasiChar D.E, (∀ u : unitFiltration D.E 1, χ u.val = D.principalProduct k u) ∧
      (∀ t : Fˣ, χ (ιD t) = ξ (ιA t)) ∧ χ γ = z := by
  let ω : ContinuousQuasiChar F :=
    ξ.comp ⟨ιA, Units.continuous_map (LanglandsFirstMainLemma.continuous_algebraMap F A.E)⟩
  exact BoundaryCharacterExtension.exists_unique F D.E D.degree D.res m hp γ hγ ω
    (D.principalProduct k) h htriv (A.principalProduct_base D g hAD ξ hξ k hk) n hn z hz

end GL3LLC.CubicParameter
