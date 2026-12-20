import GL3LLC.SelfTwistPairing
import GL3LLC.FiniteGaloisRepresentations

/-!
# Extension of an invariant self-twist

The invertible intertwiner of a character on a normal subgroup spans a
line by Schur's lemma. Every element fixing the character preserves this
line. Its action on the line supplies a self-twist of the representation
on the stabilizing group, without choosing lifts of its elements.
-/

namespace GL3LLC.SelfTwist

open CategoryTheory MonomialInduction FiniteGaloisRepresentations

variable {G P H : Type} [Group G] [Group P] [Group H]

/-- An endomorphism of the same conjugation character is proportional
to the chosen invertible intertwiner. -/
theorem scalar_of_conjugation (V : FDRep ℂ G) [Nontrivial V]
    (hi : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (χ : X V) (T : Module.End ℂ V)
    (hT : ∀ g, V.ρ g * T * V.ρ g⁻¹ = (χ.val g : ℂ) • T) :
    ∃ c : ℂ, T = c • A V χ := by
  let Q := T * (↑(AUnit V χ)⁻¹ : Module.End ℂ V)
  have hQ : Q * A V χ = T := by
    unfold Q
    rw [mul_assoc, show (↑(AUnit V χ)⁻¹ : Module.End ℂ V) * A V χ = 1 from
      Units.inv_mul _, mul_one]
  have hcomm (g : G) : Q * V.ρ g = V.ρ g * Q := by
    have h := congrArg (fun B => B * V.ρ g) (hT g)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, smul_mul_assoc] at h
    apply (isUnit_A V χ).mul_right_cancel
    rw [mul_assoc, rho_mul_A, mul_smul_comm, ← mul_assoc, hQ, mul_assoc, hQ, h]
  obtain ⟨c,hc⟩ := CyclicRestriction.scalar_of_commuting V hi Q hcomm
  rw [hc, smul_mul_assoc, one_mul] at hQ
  exact ⟨c,hQ.symm⟩

/-- A stable line spanned by an invertible operator gives a self-twist
with that operator as its intertwiner. -/
theorem of_stable_line (V : FDRep ℂ G) [Nontrivial V] (T : Module.End ℂ V)
    (ht : IsUnit T) (h : ∀ g, ∃ c : ℂ, V.ρ g * T * V.ρ g⁻¹ = c • T) :
    ∃ μ : X V, ∀ g, V.ρ g * T * V.ρ g⁻¹ = (μ.val g : ℂ) • T := by
  let R : Representation ℂ G (Module.End ℂ V) := Representation.linHom V.ρ V.ρ
  choose a ha using (show ∀ g, ∃ c : ℂ, R g T = c • T from h)
  let μ : G →* ℂˣ := MonoidHom.toHomUnits
    { toFun := a
      map_one' := by
        apply smul_left_injective ℂ ht.ne_zero
        change a 1 • T = (1 : ℂ) • T
        rw [← ha, map_one, Module.End.one_apply, one_smul]
      map_mul' := by
        intro g k
        apply smul_left_injective ℂ ht.ne_zero
        change a (g*k) • T = (a g * a k) • T
        rw [← ha, map_mul, Module.End.mul_apply, ha, map_smul, ha, smul_smul, mul_comm] }
  refine ⟨⟨μ,?_⟩,ha⟩
  change Nonempty (V ≅ twist V μ)
  apply Nonempty.map Iso.symm
  let e := LinearEquiv.ofBijective T ((Module.End.isUnit_iff T).mp ht)
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change T * (a g • V.ρ g) = V.ρ g * T
  have he : V.ρ g * T * V.ρ g⁻¹ = a g • T := ha g
  rw [mul_smul_comm, ← smul_mul_assoc, ← he, mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, mul_one]

variable (j : P →* G) (hj : j.range.Normal) (i : H →* G) (hij : j.range ≤ i.range)
  (V : FDRep ℂ G) (hd : Module.finrank ℂ V = 3)
  (hi : ∀ U : Submodule ℂ V, (∀ p v, v ∈ U → V.ρ (j p) v ∈ U) → U = ⊥ ∨ U = ⊤)
  (χ : X (resRep j V))

include hj hi

/-- On an arbitrary stabilizing subgroup, the induced self-twist agrees
with the original one on the intersection of the two images. -/
theorem extend_on_range [Nontrivial V]
    (hfix : ∀ g ∈ i.range, ∀ p q : P, j q = g * j p * g⁻¹ → χ.val q = χ.val p) :
    ∃ μ : X (resRep i V), ∀ p, j p ∈ i.range → ∀ h, i h = j p → μ.val h = χ.val p := by
  letI : Nontrivial (resRep j V) := inferInstanceAs (Nontrivial V)
  letI : Nontrivial (resRep i V) := inferInstanceAs (Nontrivial V)
  let T : Module.End ℂ V := A (resRep j V) χ
  have ht : IsUnit T := isUnit_A (resRep j V) χ
  let R : Representation ℂ G (Module.End ℂ V) := Representation.linHom V.ρ V.ρ
  have he (p : P) : R (j p) T = (χ.val p : ℂ) • T := by
    change V.ρ (j p) * T * V.ρ (j p)⁻¹ = _
    rw [← map_inv j]
    exact conjugate_A (resRep j V) χ p
  have hs (h : H) : ∃ c : ℂ, R (i h) T = c • T := by
    refine scalar_of_conjugation (resRep j V) hi χ (R (i h) T) ?_
    intro p
    obtain ⟨q,hq⟩ := hj.conj_mem' (j p) ⟨p,rfl⟩ (i h)
    have hχ := hfix (i h)⁻¹ (i.range.inv_mem ⟨h,rfl⟩) p q (by rw [inv_inv]; exact hq)
    have heq : j p * i h = i h * j q := by rw [hq, ← mul_assoc, mul_inv_cancel_left]
    change V.ρ (j p) * R (i h) T * V.ρ (j p⁻¹) = _
    rw [map_inv j]
    change R (j p) (R (i h) T) = (χ.val p : ℂ) • R (i h) T
    rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply,
      he, map_smul, hχ]
  obtain ⟨μ,hμ⟩ := of_stable_line (resRep i V) T ht (by
    intro h
    change ∃ c : ℂ, V.ρ (i h) * T * V.ρ (i h⁻¹) = c • T
    rw [map_inv i]
    exact hs h)
  refine ⟨μ, fun p _ h hh => Units.ext ?_⟩
  apply smul_left_injective ℂ ht.ne_zero
  have hm := hμ h
  change V.ρ (i h) * T * V.ρ (i h⁻¹) = (μ.val h : ℂ) • T at hm
  rw [map_inv i, hh] at hm
  exact hm.symm.trans (he p)

include hd

include hij in
/-- Extension to a stabilizing subgroup containing the normal image. -/
theorem extend_subgroup
    (hfix : ∀ g ∈ i.range, ∀ p q : P, j q = g * j p * g⁻¹ → χ.val q = χ.val p) :
    ∃ μ : X (resRep i V), ∀ p h, i h = j p → μ.val h = χ.val p := by
  letI := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ V by omega)
  obtain ⟨μ,hμ⟩ := extend_on_range j hj i V hi χ hfix
  exact ⟨μ, fun p => hμ p (hij ⟨p,rfl⟩)⟩

/-- An invariant self-twist of the irreducible restriction extends to the ambient group. -/
theorem extend_fixed
    (hfix : ∀ (g : G) (p q : P), j q = g * j p * g⁻¹ → χ.val q = χ.val p) :
    ∃ μ : X V, μ.val.comp j = χ.val := by
  obtain ⟨μ,hμ⟩ := extend_subgroup j hj (MonoidHom.id G) (fun g _ => ⟨g,rfl⟩)
    V hd hi χ (fun g _ => hfix g)
  exact ⟨μ, MonoidHom.ext fun p => hμ p (j p) rfl⟩

end GL3LLC.SelfTwist
