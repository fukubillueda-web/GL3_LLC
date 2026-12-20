import GL3LLC.IwahoriIndex

/-!
# The additive digits of a positive Iwahori layer

Multiplication in a positive layer adds the three residue coordinates
relative to the chosen cyclic shift. The next layer is precisely the
kernel of the digit homomorphism.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits IwahoriDigits IwahoriCosets

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π : F) = 1)
  (r : ℤ) (hr : 0 < r)

include hπ in
theorem shift_zpow_layer : HasShift F r (shift π ^ r) := by
  simpa only [mul_one] using (shift_layer π hπ).zpow r

private theorem unique_rep (g : U F r hr) :
    ∃! x, (rep F r hr (shift π ^ r).val (shift_zpow_layer π hπ r).1 x)⁻¹ * g.val ∈
      U F (r + 1) (by omega) :=
  exists_unique_rep F r hr _ _ (shift_zpow_layer π hπ r).2
    (shift π ^ r).mul_inv (shift π ^ r).inv_mul g.val g.property

/-- The three residue coordinates of the quotient at depth r. -/
def digitHom : U F r hr →* Multiplicative (Fin 3 → ResidueField F) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (unique_rep π hπ r hr g).exists.choose)
    (by
      intro g k
      have hg := (unique_rep π hπ r hr g).exists.choose_spec
      have hk := (unique_rep π hπ r hr k).exists.choose_spec
      exact congrArg Multiplicative.ofAdd ((unique_rep π hπ r hr (g * k)).unique
        (unique_rep π hπ r hr (g * k)).exists.choose_spec (IwahoriPlane.mul_digit F _ _ _ _ hg hk)))

theorem digitHom_spec (g : U F r hr) :
    InIwahoriPower F (r + 1) (g.val.val - 1 -
      (shift π ^ r).val * diag F (digitHom π hπ r hr g).toAdd) :=
  (IwahoriPlane.rep_inv_mul_mem_iff F _ _ _ _ _ _).mp
    (unique_rep π hπ r hr g).exists.choose_spec

theorem digitHom_eq_iff (g : U F r hr) (x : Fin 3 → ResidueField F) :
    (digitHom π hπ r hr g).toAdd = x ↔
      InIwahoriPower F (r + 1) (g.val.val - 1 - (shift π ^ r).val * diag F x) := by
  constructor
  · rintro rfl
    exact digitHom_spec π hπ r hr g
  · intro h
    exact (unique_rep π hπ r hr g).unique (unique_rep π hπ r hr g).exists.choose_spec
      ((IwahoriPlane.rep_inv_mul_mem_iff F _ _ _ _ _ _).mpr h)

theorem digitHom_surjective : Function.Surjective (digitHom π hπ r hr) := by
  intro x
  let g : U F r hr := ⟨_, rep_mem F r hr (shift π ^ r).val (shift_zpow_layer π hπ r).1 x.toAdd⟩
  refine ⟨g, Multiplicative.toAdd.injective ((digitHom_eq_iff π hπ r hr g x.toAdd).mpr ?_)⟩
  intro i j
  simp [g]

theorem digitHom_ker :
    (digitHom π hπ r hr).ker = (U F (r + 1) (by omega)).subgroupOf (U F r hr) := by
  ext g
  change (digitHom π hπ r hr g).toAdd = 0 ↔ g.val ∈ U F (r + 1) (by omega)
  rw [digitHom_eq_iff, IwahoriPlane.diag_zero, mul_zero, sub_zero, mem_U]

end
end GL3LLC.IwahoriNormalizer
