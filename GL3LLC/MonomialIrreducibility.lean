import GL3LLC.CubicInductionDeterminant
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A character obstruction to reducibility in dimension three

In the cubic induction argument of Proposition `prop:imprimitive-list`,
a proper nonzero invariant subspace gives a line either in the
representation or in its dual. A cyclic inducing vector and a separating
functional then detect an extension of the inducing character.
-/

namespace GL3LLC.MonomialIrreducibility

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

/-- The action on an invariant line is given by a character of the group. -/
private theorem character_of_line (R : Representation ℂ G V) (U : Submodule ℂ V)
    (hU : ∀ g w, w ∈ U → R g w ∈ U) (hdim : Module.finrank ℂ U = 1) :
    ∃ x : V, x ≠ 0 ∧ ∃ ψ : G →* ℂˣ, ∀ g, R g x = (ψ g : ℂ) • x := by
  obtain ⟨x, hx, hspan⟩ := finrank_eq_one_iff'.mp hdim
  have hx' : (x : V) ≠ 0 := fun h => hx (Submodule.coe_eq_zero.mp h)
  have hscalar (g : G) : ∃ c : ℂ, R g x = c • (x : V) := by
    obtain ⟨c, hc⟩ := hspan ⟨R g x, hU g x x.property⟩
    exact ⟨c, congrArg Subtype.val hc.symm⟩
  choose c hc using hscalar
  let ψ : G →* ℂ :=
    { toFun := c
      map_one' := by
        apply smul_left_injective ℂ hx'
        dsimp only
        rw [← hc, map_one, Module.End.one_apply, one_smul]
      map_mul' := by
        intro g k
        apply smul_left_injective ℂ hx'
        dsimp only
        rw [← hc, map_mul, Module.End.mul_apply, hc, map_smul, hc, smul_smul, mul_comm] }
  exact ⟨x, hx', ψ.toHomUnits, hc⟩

/-- If a functional transforms by `χ` and its translates separate points,
an invariant line carries a character extending `χ`. -/
private theorem extension_of_line (R : Representation ℂ G V) (i : H →* G) (χ : H →* ℂˣ)
    (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ h w, f (R (i h) w) = (χ h : ℂ) * f w)
    (hsep : ∀ z : V, z ≠ 0 → ∃ g, f (R g z) ≠ 0)
    (U : Submodule ℂ V) (hU : ∀ g w, w ∈ U → R g w ∈ U)
    (hdim : Module.finrank ℂ U = 1) :
    ∃ ψ : G →* ℂˣ, ψ.comp i = χ := by
  obtain ⟨x, hx, ψ, hψ⟩ := character_of_line R U hU hdim
  obtain ⟨g, hg⟩ := hsep x hx
  have hfx : f x ≠ 0 := by
    intro h
    rw [hψ, map_smul, h, smul_zero] at hg
    exact hg rfl
  refine ⟨ψ, MonoidHom.ext fun h => Units.ext (mul_right_cancel₀ hfx ?_)⟩
  rw [MonoidHom.comp_apply, ← hf, hψ, map_smul, smul_eq_mul]

/-- A three-dimensional representation with a cyclic vector and separating
functional of the same inducing character is irreducible when that
character does not extend. No finiteness of either group is needed. -/
theorem irreducible_of_no_extension [FiniteDimensional ℂ V]
    (R : Representation ℂ G V) (i : H →* G) (χ : H →* ℂˣ)
    (v : V) (f : V →ₗ[ℂ] ℂ) (hdim : Module.finrank ℂ V = 3)
    (hv : ∀ h, R (i h) v = (χ h : ℂ) • v)
    (hf : ∀ h w, f (R (i h) w) = (χ h : ℂ) * f w)
    (hcyc : ∀ p : V →ₗ[ℂ] ℂ, p ≠ 0 → ∃ g, p (R g v) ≠ 0)
    (hsep : ∀ z : V, z ≠ 0 → ∃ g, f (R g z) ≠ 0)
    (hne : ∀ ψ : G →* ℂˣ, ψ.comp i ≠ χ)
    (U : Submodule ℂ V) (hU : ∀ g w, w ∈ U → R g w ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_contra! h
  have hlo := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h.1)
  have hhi := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h.2)
  rw [finrank_bot] at hlo
  rw [finrank_top] at hhi
  by_cases hline : Module.finrank ℂ U = 1
  · obtain ⟨ψ, hψ⟩ := extension_of_line R i χ f hf hsep U hU hline
    exact hne ψ hψ
  have hdual : Module.finrank ℂ U.dualAnnihilator = 1 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    omega
  have hstable : ∀ g p, p ∈ U.dualAnnihilator → R.dual g p ∈ U.dualAnnihilator := by
    intro g p hp
    exact (Submodule.mem_dualAnnihilator _).mpr fun w hw =>
      (Submodule.mem_dualAnnihilator p).mp hp _ (hU g⁻¹ w hw)
  have hev : ∀ h (p : Module.Dual ℂ V), (R.dual (i h) p) v = (χ⁻¹ h : ℂ) * p v := by
    intro h p
    change p (R (i h)⁻¹ v) = _
    rw [← map_inv, hv, map_smul, smul_eq_mul, map_inv, MonoidHom.inv_apply]
  have hsep' : ∀ p : Module.Dual ℂ V, p ≠ 0 → ∃ g, (R.dual g p) v ≠ 0 := by
    intro p hp
    obtain ⟨g, hg⟩ := hcyc p hp
    refine ⟨g⁻¹, ?_⟩
    change p (R (g⁻¹)⁻¹ v) ≠ 0
    rwa [inv_inv]
  obtain ⟨ψ, hψ⟩ := extension_of_line R.dual i χ⁻¹ (Module.Dual.eval ℂ V v)
    hev hsep' U.dualAnnihilator hstable hdual
  apply hne ψ⁻¹
  change (ψ.comp i)⁻¹ = χ
  rw [hψ]
  exact inv_inv χ

end GL3LLC.MonomialIrreducibility
