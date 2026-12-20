import GL3LLC.CompactInductionTransitivity
import GL3LLC.CompactLineCriterion

/-!
# Compact induction of a one-dimensional type

In the odd-depth case the type itself acts by a character. Its orbit
basis over the single coset of the type group in itself identifies it
with induction of that character, so transitivity gives the scalar model.
-/

namespace GL3LLC.OddTypeLine

open CompactLineCriterion

variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]

/-- Pass from a one-dimensional inducing representation to its scalar
character without choosing coordinates on the ambient representation. -/
theorem exists_character (V : Type) [AddCommGroup V] [Module ℂ V]
    (J : Subgroup G) (Λ : Representation ℂ J W) (hdim : Module.finrank ℂ W = 1) :
    ∃ χ : J →* ℂˣ, (∀ j v, Λ j v = (χ j : ℂ) • v) ∧
      ∀ ρ : Representation ℂ G V, VectorInduction.IsInduced J Λ ρ →
        CompactInducedLine.IsInduced J χ ρ := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hdim
  choose a ha using fun j => hspan (Λ j v)
  let χ : J →* ℂˣ := MonoidHom.toHomUnits
    { toFun := a
      map_one' := by
        apply smul_left_injective ℂ hv
        change a 1 • v = (1 : ℂ) • v
        rw [ha, map_one, Module.End.one_apply, one_smul]
      map_mul' := by
        intro i j
        apply smul_left_injective ℂ hv
        change a (i * j) • v = (a i * a j) • v
        rw [ha, map_mul, Module.End.mul_apply, ← ha j, map_smul, ← ha i,
          mul_smul, smul_comm (a i) (a j)] }
  refine ⟨χ, ?_, ?_⟩
  · intro j w
    obtain ⟨c, rfl⟩ := hspan w
    change Λ j (c • v) = a j • c • v
    rw [map_smul, ← ha, smul_comm c (a j)]
  · intro ρ hρ
    apply VectorInduction.transitivity J J le_rfl χ Λ ρ _ hρ
    have hli : LinearIndependent ℂ (fun _ : Unit => v) := linearIndependent_unique_iff.mpr hv
    let b := basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_unit.trans hdim.symm)
    refine induced_of_orbit_basis Λ _ _ (fun _ : Unit => 1) ?_
      (fun z w _ => Subsingleton.elim z w) v ?_ b ?_
    · exact fun g => ⟨(), Subgroup.mem_subgroupOf.mpr (g * (1 : J)⁻¹).property⟩
    · exact fun i => (ha i.val).symm
    · intro z
      simp [b]

end GL3LLC.OddTypeLine
