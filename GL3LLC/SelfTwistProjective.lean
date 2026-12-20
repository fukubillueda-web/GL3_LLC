import GL3LLC.TorusEigenspace
import GL3LLC.SelfTwistPairing
import GL3LLC.FiniteGaloisRepresentations

/-!
# Conjugation preserving the commutator pairing

For `lem:linear-Galois-invariance`, a permutation of the self-twists
preserving their pairing gives commuting operators on the endomorphism
space. A common eigenvector is invertible because its image is stable under
all the self-twist operators. These span the full matrix algebra, so the
intertwiner is unique up to a scalar. The scalars form a character.
-/

namespace GL3LLC.SelfTwist

open CategoryTheory MonomialInduction FiniteGaloisRepresentations

variable {G : Type} [Group G] (V : FDRep ℂ G)

/-- Cancellation of the two commutator factors makes the operators
`U ↦ Aχ U (A(d χ))⁻¹` commute. -/
private theorem exists_joint_intertwiner [Nontrivial V] (d : X V ≃* X V)
    (B : X V →* X V →* ℂˣ)
    (hcomm : ∀ χ η, A V χ * A V η = (B χ η : ℂ) • (A V η * A V χ))
    (hB : ∀ χ η, B (d χ) (d η) = B χ η) :
    ∃ U : Module.End ℂ V, U ≠ 0 ∧
      ∀ χ, ∃ c : ℂ, A V χ * U = c • (U * A V (d χ)) := by
  let L : X V → Module.End ℂ (Module.End ℂ V) := fun χ =>
    LinearMap.mulLeftRight ℂ (A V χ, ↑(AUnit V (d χ))⁻¹)
  have hL (χ : X V) (U : Module.End ℂ V) : L χ U * A V (d χ) = A V χ * U := by
    dsimp only [L, LinearMap.mulLeftRight_apply]
    rw [mul_assoc, show (↑(AUnit V (d χ))⁻¹ : Module.End ℂ V) * A V (d χ) = 1 from
      Units.inv_mul _, mul_one]
  have hL₂ (χ η : X V) (U : Module.End ℂ V) :
      L χ (L η U) * (A V (d χ) * A V (d η)) = A V χ * A V η * U := by
    rw [← mul_assoc, hL, mul_assoc, hL, mul_assoc]
  have hswap (χ η : X V) (U : Module.End ℂ V) : L χ (L η U) = L η (L χ U) := by
    apply ((isUnit_A V (d χ)).mul (isUnit_A V (d η))).mul_right_cancel
    rw [hL₂, hcomm χ η, smul_mul_assoc, hcomm (d χ) (d η), hB, mul_smul_comm, hL₂]
  obtain ⟨U, hn, hU⟩ := TorusProduct.common_eigenvector L hswap
  refine ⟨U, hn, fun χ => ?_⟩
  obtain ⟨c, hc⟩ := hU χ
  exact ⟨c, by rw [← hL, hc, smul_mul_assoc]⟩

/-- The range of a joint intertwiner is invariant under every endomorphism. -/
private theorem isUnit_of_joint (hspan : Submodule.span ℂ (Set.range (A V)) = ⊤)
    (d : X V ≃* X V) (U : Module.End ℂ V) (hn : U ≠ 0)
    (hU : ∀ χ, ∃ c : ℂ, A V χ * U = c • (U * A V (d χ))) : IsUnit U := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.range_eq_bot.mp hn)
  have hstable (T : Module.End ℂ V) : T x ∈ U.range := by
    have ht : T ∈ Submodule.span ℂ (Set.range (A V)) := hspan.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun S _ => S x ∈ U.range) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨χ, rfl⟩
      obtain ⟨c, hc⟩ := hU χ
      obtain ⟨v, rfl⟩ := hx
      exact ⟨c • A V (d χ) v, by rw [map_smul, ← Module.End.mul_apply (A V χ), hc]; rfl⟩
    · exact U.range.zero_mem
    · exact fun _ _ _ _ h k => U.range.add_mem h k
    · exact fun r _ _ h => U.range.smul_mem r h
  obtain ⟨φ, hφ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ x).mp hx0)
  have hsurj : Function.Surjective U := by
    intro y
    have hy := hstable (φ.smulRight ((φ x)⁻¹ • y))
    rw [LinearMap.smulRight_apply, smul_inv_smul₀ hφ] at hy
    exact hy
  exact (Module.End.isUnit_iff U).mpr ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- The ratio of two joint intertwiners with matching eigenvalues
centralizes the matrix algebra. -/
private theorem scalar_of_joint (hspan : Submodule.span ℂ (Set.range (A V)) = ⊤)
    (d : X V ≃* X V) (U T : Module.End ℂ V) (hu : IsUnit U)
    (h : ∀ χ, ∃ c : ℂ, A V χ * U = c • (U * A V (d χ)) ∧
      A V χ * T = c • (T * A V (d χ))) : ∃ a : ℂ, T = a • U := by
  let Q := T * (↑hu.unit⁻¹ : Module.End ℂ V)
  have hq : Q * U = T := by
    unfold Q
    rw [mul_assoc, show (↑hu.unit⁻¹ : Module.End ℂ V) * U = 1 from Units.inv_mul hu.unit,
      mul_one]
  have hc : Q ∈ Set.center (Module.End ℂ V) := by
    apply Semigroup.mem_center_iff.mpr
    intro Y
    have ht : Y ∈ Submodule.span ℂ (Set.range (A V)) := hspan.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun S _ => S * Q = Q * S) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨χ, rfl⟩
      obtain ⟨c, hcU, hcT⟩ := h χ
      apply hu.mul_right_cancel
      rw [mul_assoc, hq, hcT, mul_assoc Q, hcU, mul_smul_comm, ← mul_assoc, hq]
    · rw [zero_mul, mul_zero]
    · intro X Y _ _ hx hy
      rw [add_mul, mul_add, hx, hy]
    · intro r X _ hx
      rw [smul_mul_assoc, mul_smul_comm, hx]
  obtain ⟨a, ha, he⟩ := Module.End.mem_center_iff.mp hc
  exact ⟨a, by rw [← hq, he]; ext x; rfl⟩

/-- The two conjugation characters cancel, so `ρ(f g) U ρ(g)⁻¹` belongs to
the same joint eigenspace as `U`. -/
private theorem joint_translate (f : G ≃* G) (d : X V ≃* X V)
    (hd : ∀ χ g, (d χ).val g = χ.val (f g)) (U : Module.End ℂ V)
    (χ : X V) (c : ℂ) (hc : A V χ * U = c • (U * A V (d χ))) (g : G) :
    A V χ * (V.ρ (f g) * U * V.ρ g⁻¹) =
      c • (V.ρ (f g) * U * V.ρ g⁻¹ * A V (d χ)) := by
  have he : A V χ * V.ρ (f g) = ((d χ).val g⁻¹ : ℂ) • (V.ρ (f g) * A V χ) := by
    rw [hd, map_inv f]
    have h := congrArg (fun T => V.ρ (f g) * T) (conjugate_A V χ (f g)⁻¹)
    rwa [inv_inv, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one,
      one_mul, mul_smul_comm] at h
  rw [← mul_assoc (A V χ), ← mul_assoc (A V χ), he, smul_mul_assoc, smul_mul_assoc,
    mul_assoc (V.ρ (f g)) (A V χ), hc, mul_smul_comm, smul_mul_assoc,
    mul_assoc (V.ρ (f g) * U), rho_mul_A, mul_smul_comm, smul_comm]
  simp only [mul_assoc]

/-- A character-preserving relabelling of the spanning intertwiner lines
which preserves their commutator pairing identifies the two representations
up to a character twist. -/
theorem exists_projective_twist (hd : Module.finrank ℂ V = 3) (hcard : Nat.card (X V) = 9)
    (f : G ≃* G) (d : X V ≃* X V) (hd' : ∀ χ g, (d χ).val g = χ.val (f g))
    (B : X V →* X V →* ℂˣ)
    (hcomm : ∀ χ η, A V χ * A V η = (B χ η : ℂ) • (A V η * A V χ))
    (hB : ∀ χ η, B (d χ) (d η) = B χ η) :
    ∃ α : G →* ℂˣ, Nonempty (resRep f.toMonoidHom V ≅ twist V α) := by
  have hpos : 0 < Module.finrank ℂ V := by omega
  letI := Module.nontrivial_of_finrank_pos hpos
  letI := fintype V hpos
  have hspan := span_A_eq_top V hpos (by rw [← Nat.card_eq_fintype_card, hcard, hd]; rfl)
  obtain ⟨U, hn, hU⟩ := exists_joint_intertwiner V d B hcomm hB
  have hu := isUnit_of_joint V hspan d U hn hU
  let R : Representation ℂ G (Module.End ℂ V) := Representation.linHom V.ρ (V.ρ.comp f.toMonoidHom)
  have hscalar (g : G) : ∃ a : ℂ, R g U = a • U := by
    change ∃ a : ℂ, V.ρ (f g) * U * V.ρ g⁻¹ = a • U
    refine scalar_of_joint V hspan d U _ hu (fun χ => ?_)
    obtain ⟨c, hc⟩ := hU χ
    exact ⟨c, hc, joint_translate V f d hd' U χ c hc g⟩
  choose a ha using hscalar
  let α : G →* ℂˣ := MonoidHom.toHomUnits
    { toFun := a
      map_one' := by
        apply smul_left_injective ℂ hn
        change a 1 • U = (1 : ℂ) • U
        rw [← ha, map_one, Module.End.one_apply, one_smul]
      map_mul' := by
        intro g k
        apply smul_left_injective ℂ hn
        change a (g*k) • U = (a g * a k) • U
        rw [← ha, map_mul, Module.End.mul_apply, ha, map_smul, ha, smul_smul, mul_comm] }
  refine ⟨α, Nonempty.map Iso.symm ?_⟩
  let e := LinearEquiv.ofBijective U ((Module.End.isUnit_iff U).mp hu)
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change U * (a g • V.ρ g) = V.ρ (f g) * U
  have h : V.ρ (f g) * U * V.ρ g⁻¹ = a g • U := ha g
  rw [mul_smul_comm, ← smul_mul_assoc, ← h, mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, mul_one]

end GL3LLC.SelfTwist
