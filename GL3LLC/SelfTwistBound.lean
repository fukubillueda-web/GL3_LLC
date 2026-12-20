import GL3LLC.SelfTwist

/-!
# Counting self-twists

Conjugating an operator relation and testing it against any linear functional
gives a relation between characters. Dedekind independence therefore separates
all coefficients, giving the bound and equality case of lem:general-self-twists.
-/

namespace GL3LLC.SelfTwist

variable {G : Type} [Group G] (V : FDRep ℂ G)

theorem conjugate_A (χ : X V) (g : G) :
    V.ρ g * A V χ * V.ρ g⁻¹ = (χ.val g : ℂ) • A V χ := by
  rw [rho_mul_A, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem linearIndependent_A (hV : 0 < Module.finrank ℂ V) :
    LinearIndependent ℂ (A V) := by
  letI := Module.nontrivial_of_finrank_pos hV
  let ψ : X V → G →* ℂ := fun χ => (Units.coeHom ℂ).comp χ.val
  have hinj : Function.Injective ψ := by
    intro χ η h
    exact Subtype.ext (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h g))
  have hind : LinearIndependent ℂ (fun χ : X V => (ψ χ : G → ℂ)) :=
    (linearIndependent_monoidHom G ℂ).comp ψ hinj
  rw [linearIndependent_iff'] at hind ⊢
  intro S c hc χ hχ
  have hne : A V χ ≠ 0 := (isUnit_A V χ).ne_zero
  obtain ⟨φ, hφ⟩ := not_forall.mp (mt
    (Module.forall_dual_apply_eq_zero_iff ℂ (A V χ)).mp hne)
  have hsum : ∑ η ∈ S, (c η * φ (A V η)) • (ψ η : G → ℂ) = 0 := by
    funext g
    rw [Finset.sum_apply, Pi.zero_apply]
    have he := congrArg (fun B => φ (V.ρ g * B * V.ρ g⁻¹)) hc
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      conjugate_A, map_sum, map_smul, smul_eq_mul, mul_zero, zero_mul, map_zero] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro η _
    change c η * φ (A V η) * (η.val g : ℂ) = _
    ac_rfl
  exact (mul_eq_zero.mp (hind S (fun η => c η * φ (A V η)) hsum χ hχ)).resolve_right hφ

noncomputable abbrev fintype (hV : 0 < Module.finrank ℂ V) : Fintype (X V) :=
  letI := (linearIndependent_A V hV).finite
  Fintype.ofFinite _

theorem card_le (hV : 0 < Module.finrank ℂ V) [Fintype (X V)] :
    Fintype.card (X V) ≤ Module.finrank ℂ V ^ 2 := by
  rw [pow_two, ← Module.finrank_linearMap ℂ ℂ V V]
  exact (linearIndependent_A V hV).fintype_card_le_finrank

theorem span_A_eq_top (hV : 0 < Module.finrank ℂ V) [Fintype (X V)]
    (h : Fintype.card (X V) = Module.finrank ℂ V ^ 2) :
    Submodule.span ℂ (Set.range (A V)) = ⊤ := by
  apply (linearIndependent_A V hV).span_eq_top_of_card_eq_finrank
  rw [pow_two, ← Module.finrank_linearMap ℂ ℂ V V] at h
  exact h

/-- At the bound, the invertible intertwiners form a basis of the full endomorphism algebra. -/
noncomputable def basis (hV : 0 < Module.finrank ℂ V) [Fintype (X V)]
    (h : Fintype.card (X V) = Module.finrank ℂ V ^ 2) :
    Module.Basis (X V) ℂ (Module.End ℂ V) :=
  Module.Basis.mk (linearIndependent_A V hV) (span_A_eq_top V hV h).ge

@[simp] theorem basis_apply (hV : 0 < Module.finrank ℂ V) [Fintype (X V)]
    (h : Fintype.card (X V) = Module.finrank ℂ V ^ 2) (χ : X V) :
    basis V hV h χ = A V χ := by
  simp only [basis, Module.Basis.mk_apply]

end GL3LLC.SelfTwist
