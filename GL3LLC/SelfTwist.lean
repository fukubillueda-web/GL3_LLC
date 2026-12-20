import GL3LLC.MonomialTwist

/-!
# The group of self-twists

For lem:general-self-twists, take determinants of the twist isomorphism
and choose invertible operators of the prescribed conjugation characters.
-/

namespace GL3LLC.SelfTwist

open CategoryTheory MonomialInduction CubicInductionConstant

noncomputable section

variable {G : Type} [Group G] (V : FDRep ℂ G)

theorem pow_finrank (ψ : G →* ℂˣ) (h : Nonempty (V ≅ twist V ψ)) :
    ψ ^ Module.finrank ℂ V = 1 := by
  obtain ⟨e⟩ := h
  apply (mul_eq_left (a := determinantCharacter V)).mp
  rw [← determinantCharacter_twist]
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change LinearMap.det ((twist V ψ).ρ g) = LinearMap.det (V.ρ g)
  rw [FDRep.Iso.conj_ρ e]
  exact LinearMap.det_conj _ (FDRep.isoToLinearEquiv e)

private def twistIso {W : FDRep ℂ G} (e : V ≅ W) (ψ : G →* ℂˣ) :
    twist V ψ ≅ twist W ψ :=
  Action.mkIso (FDRep.isoToLinearEquiv e).toFGModuleCatIso (fun g => by
    ext : 1
    let L := FDRep.isoToLinearEquiv e
    change L.toLinearMap.comp ((ψ g : ℂ) • V.ρ g) =
      ((ψ g : ℂ) • W.ρ g).comp L.toLinearMap
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, FDRep.Iso.conj_ρ e,
      LinearEquiv.conj_apply, LinearEquiv.coe_coe, L, LinearEquiv.symm_apply_apply])

/-- The characters whose twists are isomorphic to the given representation. -/
def X : Subgroup (G →* ℂˣ) where
  carrier := {ψ | Nonempty (V ≅ twist V ψ)}
  one_mem' := ⟨eqToIso (twist_one V).symm⟩
  mul_mem' := by
    rintro ψ χ ⟨e⟩ ⟨f⟩
    exact ⟨f ≪≫ twistIso V e χ ≪≫ eqToIso (twist_twist V ψ χ)⟩
  inv_mem' := by
    rintro ψ ⟨e⟩
    have he : twist (twist V ψ) ψ⁻¹ = V := by
      rw [twist_twist, show ψ * ψ⁻¹ = 1 by ext; simp, twist_one]
    exact ⟨eqToIso he.symm ≪≫ (twistIso V e ψ⁻¹).symm⟩

private def iso (χ : X V) : twist V χ.val ≅ V :=
  (Classical.choice (show Nonempty (V ≅ twist V χ.val) from χ.property)).symm

/-- An invertible operator of conjugation character χ. -/
def AUnit (χ : X V) : (Module.End ℂ V)ˣ :=
  let L := FDRep.isoToLinearEquiv (iso V χ)
  ⟨L.toLinearMap, L.symm.toLinearMap, by ext v; exact L.apply_symm_apply v,
    by ext v; exact L.symm_apply_apply v⟩

def A (χ : X V) : Module.End ℂ V := AUnit V χ

theorem isUnit_A (χ : X V) : IsUnit (A V χ) := (AUnit V χ).isUnit

theorem rho_mul_A (χ : X V) (g : G) :
    V.ρ g * A V χ = (χ.val g : ℂ) • (A V χ * V.ρ g) := by
  ext v
  change V.ρ g (FDRep.isoToLinearEquiv (iso V χ) v) =
    (χ.val g : ℂ) • FDRep.isoToLinearEquiv (iso V χ) (V.ρ g v)
  have h (v : twist V χ.val) :
      V.ρ g (FDRep.isoToLinearEquiv (iso V χ) v) =
        FDRep.isoToLinearEquiv (iso V χ) ((twist V χ.val).ρ g v) := by
    simp only [FDRep.Iso.conj_ρ (iso V χ), LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (h v).trans (map_smul (FDRep.isoToLinearEquiv (iso V χ)) (χ.val g : ℂ) (V.ρ g v))

end

end GL3LLC.SelfTwist
