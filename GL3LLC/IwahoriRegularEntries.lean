import GL3LLC.IwahoriRegular
import GL3LLC.IwahoriMonomial
import GL3LLC.IwahoriBruhat
import GL3LLC.IwahoriDigitAction

/-!
# Intertwining of regular Iwahori characters

In a critical position a single matrix entry realizes the corresponding
residue coordinate. Thus a regular character is nontrivial on every such
entry subgroup. Bruhat elimination on the two sides uses only the first
positive layer, which fixes the character, and reduces intertwining to
the monomial case.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits IwahoriDigits
  CubicResidueData ResidualCharThree

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π : F) = 1)
  (r : ℤ) (hr : 0 < r)

/-- At each level there is only one critical row in a given column.
The other rows already satisfy the bounds for the next level. -/
theorem IsCritical.other_row {r : ℤ} {i j : Fin 3} (hij : IsCritical r i j)
    {k : Fin 3} (hk : k ≠ i) :
    entryDepth (r+1) k j = entryDepth r k j := by
  unfold entryDepth
  unfold IsCritical at hij
  omega

/-- A single entry realizes any desired digit in the critical column. -/
theorem exists_single_digit (i j : Fin 3) (hij : IsCritical r i j) (t : ResidueField F) :
    ∃ g : U F r hr, (∃ x : F, g.val.val = 1 + Matrix.single i j x) ∧
      (digitHom π hπ r hr g).toAdd = Pi.single j t := by
  let X := (shift π ^ r).val * diag F (Pi.single j t)
  have hx : InIwahoriPower F r X :=
    scaled_digit_mem F (shift_zpow_layer π hπ r).1 _
  have hs : InIwahoriPower F r (Matrix.single i j (X i j)) :=
    IwahoriTraceDual.single_mem F i j (hx i j)
  let g : U F r hr := ⟨_, oneAdd_mem F r hr _ hs⟩
  refine ⟨g,⟨X i j,rfl⟩,(digitHom_eq_iff π hπ r hr g _).mpr ?_⟩
  change InIwahoriPower F (r+1) (1 + Matrix.single i j (X i j) - 1 - X)
  rw [add_sub_cancel_left]
  intro k l
  rw [Matrix.sub_apply]
  by_cases hl : l = j
  · subst l
    by_cases hk : k = i
    · subst k
      rw [Matrix.single_apply_same, sub_self]
      exact zero_mem _
    · rw [Matrix.single_apply, if_neg (fun he => hk he.1.symm), zero_sub, hij.other_row hk]
      exact neg_mem (hx k j)
  · have hz : X k l = 0 := by
      simp [X,diag,Matrix.mul_diagonal,Pi.single_eq_of_ne hl]
    rw [Matrix.single_apply, if_neg (fun he => hl he.2.symm), hz, sub_self]
    exact zero_mem _

theorem gradedChar_on_entries (θ : FiniteAddChar (ResidueField F)) (ht : θ ≠ 1)
    (a : Coeff F) :
    RegularOnEntries F r hr (gradedChar π hπ r hr θ a) := by
  intro i j hij
  obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp ht
  obtain ⟨g,hx,hd⟩ := exists_single_digit π hπ r hr i j hij (y / (a j : ResidueField F))
  refine ⟨g,hx,fun he => hy ?_⟩
  have hv := congrArg Units.val he
  rw [gradedChar_apply, hd, dotProduct_single, mul_div_cancel₀ _ (a j).ne_zero] at hv
  exact hv

/-- If the character is trivial on all elements that conjugation by `g`
moves into the next layer, then `g` normalizes the Iwahori chain. -/
theorem regular_mem_K (hp : ¬ 3 ∣ r) (θ : FiniteAddChar (ResidueField F))
    (ht : θ ≠ 1) (a : Coeff F) (g : Group3 F)
    (htriv : ∀ x : U F r hr, g * x.val * g⁻¹ ∈ U F (r+1) (by omega) →
      gradedChar π hπ r hr θ a x = 1) : g ∈ K F := by
  obtain ⟨b,hb,c,hc,σ,u,hmon⟩ := bruhat_U F g
  have hbK := U_le_K F _ _ hb
  have hcK := U_le_K F _ _ hc
  apply ((K F).mul_mem_cancel_left hbK).mp
  apply ((K F).mul_mem_cancel_right hcK).mp
  refine monomial_mem_K F r hr hp _ (gradedChar_on_entries π hπ r hr θ ht a)
    σ u _ hmon ?_
  intro x hx
  let y : U F r hr := ⟨_,conj_U_of_mem_K hcK hr x.property⟩
  have hy : g * y.val * g⁻¹ ∈ U F (r+1) (by omega) := by
    change g * (c * x.val * c⁻¹) * g⁻¹ ∈ _
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      using conj_U_of_mem_K ((K F).inv_mem hbK) (by omega : 0 < r+1) hx
  rw [← htriv y hy]
  apply Units.ext
  rw [gradedChar_apply, gradedChar_apply, show (digitHom π hπ r hr y).toAdd =
    (digitHom π hπ r hr x).toAdd from digitHom_conj_U_one π hπ r hr hc x]

end GL3LLC.IwahoriNormalizer
