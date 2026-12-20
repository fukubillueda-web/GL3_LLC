import GL3LLC.SelfTwistBound
import GL3LLC.CyclicRestriction

/-!
# The commutator pairing of self-twists

Schur's lemma identifies each product of the chosen intertwiners up to a
nonzero scalar. Their commutators define an alternating bicharacter, which is
nondegenerate at the cardinality bound in lem:general-self-twists.
-/

namespace GL3LLC.SelfTwist

variable {G : Type} [Group G] (V : FDRep ℂ G)

/-- Products of intertwiners represent multiplication of characters up to scalar. -/
theorem mul_A_scalar [Nontrivial V]
    (hV : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (χ η : X V) :
    ∃ c : ℂˣ, A V χ * A V η = (c : ℂ) • A V (χ * η) := by
  let T : Module.End ℂ V := A V χ * A V η * ↑(AUnit V (χ * η))⁻¹
  have hT : T * A V (χ * η) = A V χ * A V η := by
    unfold T
    rw [mul_assoc, show (↑(AUnit V (χ * η))⁻¹ : Module.End ℂ V) * A V (χ * η) = 1 from
      Units.inv_mul _, mul_one]
  have hc (g : G) : T * V.ρ g = V.ρ g * T := by
    apply (isUnit_A V (χ * η)).mul_right_cancel
    rw [mul_assoc, rho_mul_A, mul_smul_comm, ← mul_assoc, hT,
      mul_assoc (V.ρ g), hT, ← mul_assoc (V.ρ g), rho_mul_A, smul_mul_assoc,
      mul_assoc (A V χ) (V.ρ g), rho_mul_A, mul_smul_comm,
      smul_smul, ← mul_assoc, Subgroup.coe_mul, MonoidHom.mul_apply, Units.val_mul]
  obtain ⟨c, he⟩ := CyclicRestriction.scalar_of_commuting V hV T hc
  rw [he, smul_mul_assoc, one_mul] at hT
  have hn : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hT
    exact ((isUnit_A V χ).mul (isUnit_A V η)).ne_zero hT.symm
  exact ⟨Units.mk0 c hn, hT.symm⟩

/-- A self-twist acting trivially by conjugation on all the intertwiner lines
is trivial if those lines span the full endomorphism algebra. -/
private theorem eq_one_of_commuting [Nontrivial V]
    (hspan : Submodule.span ℂ (Set.range (A V)) = ⊤) (χ : X V)
    (hχ : ∀ η, A V χ * A V η = A V η * A V χ) : χ = 1 := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  have hmem : V.ρ g ∈ Submodule.span ℂ (Set.range (A V)) := hspan.symm ▸ Submodule.mem_top
  have hcomm : A V χ * V.ρ g = V.ρ g * A V χ := by
    refine Submodule.span_induction (p := fun x _ => A V χ * x = x * A V χ)
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨η, rfl⟩
      exact hχ η
    · rw [mul_zero, zero_mul]
    · intro x y _ _ hx hy
      rw [mul_add, add_mul, hx, hy]
    · intro c x _ hx
      rw [mul_smul_comm, smul_mul_assoc, hx]
  apply Units.ext
  change (χ.val g : ℂ) = 1
  apply smul_left_injective ℂ (isUnit_A V χ).ne_zero
  dsimp only
  rw [← conjugate_A, ← hcomm, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, one_smul]

/-- The alternating commutator bicharacter before imposing the cardinality bound. -/
theorem exists_pairing [Nontrivial V]
    (hV : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ B : X V →* X V →* ℂˣ,
      (∀ χ η, A V χ * A V η = (B χ η : ℂ) • (A V η * A V χ)) ∧
      (∀ χ, B χ χ = 1) := by
  choose c hc using mul_A_scalar V hV
  let b : X V → X V → ℂˣ := fun χ η => c χ η / c η χ
  have hb (χ η : X V) : A V χ * A V η = (b χ η : ℂ) • (A V η * A V χ) := by
    rw [hc χ η, hc η χ, mul_comm η χ, smul_smul, ← Units.val_mul]
    simp only [b, div_mul_cancel]
  have hr (χ η θ : X V) : b χ (η * θ) = b χ η * b χ θ := by
    apply Units.ext
    apply smul_left_injective ℂ (((isUnit_A V η).mul (isUnit_A V θ)).mul (isUnit_A V χ)).ne_zero
    dsimp only
    calc
      _ = A V χ * (A V η * A V θ) := by
        rw [hc η θ, smul_mul_assoc, mul_smul_comm, hb χ (η * θ), smul_comm]
      _ = _ := by
        rw [← mul_assoc, hb χ η, smul_mul_assoc, mul_assoc, hb χ θ, mul_smul_comm,
          ← mul_assoc, smul_smul, Units.val_mul]
  let f (χ : X V) : X V →* ℂˣ := MonoidHom.mk' (b χ) (hr χ)
  have hl (χ η : X V) : f (χ * η) = f χ * f η := by
    apply MonoidHom.ext
    intro θ
    change b (χ * η) θ = b χ θ * b η θ
    have hs (x y : X V) : b x y = (b y x)⁻¹ := (inv_div _ _).symm
    rw [hs (χ * η) θ, hr, mul_inv_rev, ← hs, ← hs, mul_comm]
  refine ⟨MonoidHom.mk' f hl, hb, fun χ => ?_⟩
  exact div_self' (c χ χ)

/-- The commutator pairing in the equality case of the self-twist bound. -/
theorem exists_nondegenerate_pairing (hdim : 0 < Module.finrank ℂ V)
    (hV : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    [Fintype (X V)] (h : Fintype.card (X V) = Module.finrank ℂ V ^ 2) :
    ∃ B : X V →* X V →* ℂˣ,
      (∀ χ η, A V χ * A V η = (B χ η : ℂ) • (A V η * A V χ)) ∧
      (∀ χ, B χ χ = 1) ∧ (∀ χ, (∀ η, B χ η = 1) → χ = 1) := by
  letI := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨B, hB, halt⟩ := exists_pairing V hV
  refine ⟨B, hB, halt, fun χ hχ => eq_one_of_commuting V (span_A_eq_top V hdim h) χ ?_⟩
  intro η
  rw [hB χ η, hχ, Units.val_one, one_smul]

end GL3LLC.SelfTwist
