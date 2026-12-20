import GL3LLC.IwahoriIndex

/-!
# Monomial intertwining for regular Iwahori characters

The critical entries at a level prime to three form a directed cycle.
Conjugation by a monomial matrix changes an entry's degree by the
difference of two shifts. Regularity rules out a strict increase along
the cycle, so all three shifts coincide.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits

/-- This entry changes its scalar depth in the next Iwahori layer. -/
def IsCritical (m : ℤ) (i j : Fin 3) : Prop := 3 ∣ m + (i.val : ℤ) - (j.val : ℤ)

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The character is nontrivial on each of the three critical entry subgroups. -/
def RegularOnEntries (m : ℤ) (hm : 0 < m) (χ : U F m hm →* ℂˣ) : Prop :=
  ∀ i j, IsCritical m i j → ∃ g : U F m hm,
    (∃ x : F, g.val.val = 1 + Matrix.single i j x) ∧ χ g ≠ 1

/-- Monotonicity around the three critical entries forces equality. -/
theorem critical_cycle (m : ℤ) (hp : ¬ 3 ∣ m) (d : Fin 3 → ℤ)
    (hd : ∀ i j, IsCritical m i j → d i ≤ d j) (i : Fin 3) : d i = d 0 := by
  rcases show m % 3 = 1 ∨ m % 3 = 2 by omega with h | h
  · have h₁ := hd 0 1 (show 3 ∣ m + 0 - 1 by omega)
    have h₂ := hd 1 2 (show 3 ∣ m + 1 - 2 by omega)
    have h₃ := hd 2 0 (show 3 ∣ m + 2 - 0 by omega)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega
  · have h₁ := hd 1 0 (show 3 ∣ m + 1 - 0 by omega)
    have h₂ := hd 2 1 (show 3 ∣ m + 2 - 1 by omega)
    have h₃ := hd 0 2 (show 3 ∣ m + 0 - 2 by omega)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega

section MatrixIdentities

variable {F : Type} [Field F] (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Fˣ) (a : Group3 F)
  (ha : ∀ i j, a.val i j = if i = σ j then (u j : F) else 0)

include ha

theorem monomial_inv (i j : Fin 3) :
    (a⁻¹).val i (σ j) = if i = j then (↑((u j)⁻¹ : Fˣ) : F) else 0 := by
  have h := congrArg (fun X : Mat F => X i j) a.inv_mul
  change ((a⁻¹).val * a.val) i j = (1 : Mat F) i j at h
  simp only [Matrix.mul_apply, ha, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.one_apply] at h
  calc
    (a⁻¹).val i (σ j) = (a⁻¹).val i (σ j) * (u j : F) * ((u j)⁻¹ : Fˣ) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [h]; split <;> simp

/-- A monomial matrix carries a single entry to the permuted entry
and multiplies it by the ratio of the corresponding column factors. -/
theorem monomial_conjugate_single (i j : Fin 3) (x : F) :
    a.val * Matrix.single i j x * (a⁻¹).val =
      Matrix.single (σ i) (σ j) ((u i : F) * x * ((u j)⁻¹ : Fˣ)) := by
  ext r c
  obtain ⟨k,rfl⟩ := σ.surjective c
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, ha, monomial_inv σ u a ha, Matrix.single_apply]
    by_cases hr : r = σ i
    · subst r
      by_cases hj : j = k
      · subst k
        simp
      · simp [hj, σ.injective.eq_iff]
    · simp [hr, Ne.symm hr]
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  · simp

end MatrixIdentities

/-- The degree of the nonzero entry in each column, in lattice-chain indices. -/
noncomputable def columnShift (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Fˣ) (i : Fin 3) : ℤ :=
  3 * unitOrder F (u i) + (i.val : ℤ) - ((σ i).val : ℤ)

theorem monomial_hasShift (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Fˣ) (a : Group3 F)
    (ha : ∀ i j, a.val i j = if i = σ j then (u j : F) else 0)
    (r : ℤ) (hr : ∀ i, columnShift F σ u i = r) :
    HasShift F r a := by
  constructor
  · intro i j
    rw [ha]
    split
    · rename_i he
      subst i
      have hj := hr j
      rw [mem_lattice, ord_coe_eq_unitOrder, WithTop.coe_le_coe]
      unfold columnShift at hj
      unfold entryDepth
      omega
    · exact zero_mem _
  · intro i c
    obtain ⟨j,rfl⟩ := σ.surjective c
    rw [monomial_inv σ u a ha]
    split
    · rename_i he
      subst i
      have hj := hr j
      rw [mem_lattice, ord_coe_eq_unitOrder, WithTop.coe_le_coe, order_inv]
      unfold columnShift at hj
      unfold entryDepth
      omega
    · exact zero_mem _

theorem monomial_deeper (m : ℤ) (hm : 0 < m)
    (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Fˣ) (a : Group3 F)
    (ha : ∀ i j, a.val i j = if i = σ j then (u j : F) else 0)
    (i j : Fin 3) (hd : columnShift F σ u j < columnShift F σ u i)
    (g : U F m hm) (x : F) (hx : g.val.val = 1 + Matrix.single i j x) :
    a * g.val * a⁻¹ ∈ U F (m+1) (by omega) := by
  have hx' := (mem_U F m hm _).mp g.property i j
  rw [hx, add_sub_cancel_left, Matrix.single_apply_same] at hx'
  rw [mem_U, Units.val_mul, Units.val_mul, hx, mul_add, mul_one, add_mul, Units.mul_inv,
    add_sub_cancel_left, monomial_conjugate_single σ u a ha]
  have hu (k : Fin 3) : (u k : F) ∈ lattice F (unitOrder F (u k)) := by
    rw [mem_lattice, ord_coe_eq_unitOrder]
  have hv : (↑((u j)⁻¹ : Fˣ) : F) ∈ lattice F (-unitOrder F (u j)) := by
    rw [mem_lattice, ord_coe_eq_unitOrder, order_inv]
  apply IwahoriTraceDual.single_mem
  refine lattice_antitone F ?_ (mul_mem_lattice F (mul_mem_lattice F (hu i) hx') hv)
  unfold columnShift at hd
  unfold entryDepth
  omega

/-- A monomial intertwiner of a character nontrivial on all the critical
entries belongs to the Iwahori normalizer. -/
theorem monomial_mem_K (m : ℤ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (χ : U F m hm →* ℂˣ) (hχ : RegularOnEntries F m hm χ)
    (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Fˣ) (a : Group3 F)
    (ha : ∀ i j, a.val i j = if i = σ j then (u j : F) else 0)
    (htriv : ∀ g : U F m hm, a * g.val * a⁻¹ ∈ U F (m+1) (by omega) → χ g = 1) :
    a ∈ K F := by
  refine ⟨columnShift F σ u 0,monomial_hasShift F σ u a ha _ (critical_cycle m hp _ ?_)⟩
  intro i j hij
  obtain ⟨g,⟨x,hx⟩,hne⟩ := hχ i j hij
  exact le_of_not_gt fun hd =>
    hne (htriv g (monomial_deeper F m hm σ u a ha i j hd g x hx))

end GL3LLC.IwahoriNormalizer
