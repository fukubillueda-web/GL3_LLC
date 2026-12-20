import GL3LLC.IwahoriNormalizer
import GL3LLC.IwahoriCosets
import GL3LLC.IwahoriShiftMatrix

/-!
# Indices of positive Iwahori subgroups

The first quotient records the three nonzero diagonal residues.
For each subsequent quotient, a matrix of the given shift transports
the three additive residue digits to that layer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits IwahoriDigits

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private def cosetEquiv {G X : Type} [Group G] (H J : Subgroup G) (r : X → G)
    (hr : ∀ x, r x ∈ J) (h : ∀ g ∈ J, ∃! x, (r x)⁻¹ * g ∈ H) :
    X ≃ (J ⧸ H.subgroupOf J) := by
  let t (x : X) : J := ⟨r x,hr x⟩
  refine Equiv.ofBijective (fun x => QuotientGroup.mk (t x)) ⟨?_,?_⟩
  · intro x y he
    have hx : (r x)⁻¹ * r y ∈ H :=
      (QuotientGroup.eq (a := t x) (b := t y)).mp he
    exact (h (r y) (hr y)).unique hx (by simp)
  · intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x,hx⟩ := (h _ g.property).exists
    exact ⟨x, QuotientGroup.eq.mpr hx⟩

private theorem diag_mul_inv (x : Fin 3 → (ResidueField F)ˣ) :
    diag F (fun i => x i) * diag F (fun i => ((x i)⁻¹ : (ResidueField F)ˣ)) = 1 := by
  rw [diag, diag, Matrix.diagonal_mul_diagonal]
  have h (i : Fin 3) :
      (teichmuller F (x i) : F) * (teichmuller F ((x i)⁻¹ : (ResidueField F)ˣ) : F) = 1 := by
    change ((teichmuller F (x i) *
      teichmuller F ((x i)⁻¹ : (ResidueField F)ˣ) : ringOfIntegers F) : F) = 1
    rw [← map_mul, Units.mul_inv, map_one]
    rfl
  simp only [h, Matrix.diagonal_one]

/-- The diagonal lift of a triple of nonzero residues. -/
def diagUnit (x : Fin 3 → (ResidueField F)ˣ) : Group3 F where
  val := diag F (fun i => x i)
  inv := diag F (fun i => ((x i)⁻¹ : (ResidueField F)ˣ))
  val_inv := diag_mul_inv F x
  inv_val := by simpa only [Pi.inv_apply,inv_inv] using diag_mul_inv F x⁻¹

theorem diagUnit_mem (x : Fin 3 → (ResidueField F)ˣ) : diagUnit F x ∈ I F :=
  ⟨diag_mem F _,by rw [neg_zero]; exact diag_mem F _⟩

private theorem diagUnit_coset_iff (x : Fin 3 → (ResidueField F)ˣ) (g : Group3 F) :
    (diagUnit F x)⁻¹ * g ∈ U F 1 (by decide) ↔
      InIwahoriPower F 1 (g.val - diag F (fun i => x i)) := by
  let a := diagUnit F x
  have ha := (mem_I F a).mp (diagUnit_mem F x)
  rw [mem_U, Units.val_mul]
  change InIwahoriPower F 1 ((a⁻¹).val * g.val - 1) ↔ InIwahoriPower F 1 (g.val - a.val)
  constructor
  · intro h
    simpa only [zero_add, mul_sub, ← mul_assoc, Units.mul_inv, one_mul, mul_one] using
      IwahoriTraceDual.mul_mem F ha.1 h
  · intro h
    simpa only [neg_zero, zero_add, mul_sub, Units.inv_mul] using
      IwahoriTraceDual.mul_mem F ha.2 h

/-- A matrix of shift zero has a unique diagonal unit representative modulo the radical. -/
theorem exists_unique_diagUnit (g : Group3 F) (hg : g ∈ I F) :
    ∃! x, (diagUnit F x)⁻¹ * g ∈ U F 1 (by decide) := by
  have hs := (mem_I F g).mp hg
  obtain ⟨x,hx,hu⟩ := exists_unique_digit F g.val hs.1
  have hne (i : Fin 3) : x i ≠ 0 := by
    intro hi
    have hm := IwahoriTraceDual.mul_mem F hx hs.2 i i
    simp only [neg_zero, add_zero, sub_mul, Units.mul_inv, Matrix.sub_apply,
      Matrix.one_apply_eq, diag, Matrix.diagonal_mul, hi, map_zero, Subring.coe_zero,
      zero_mul, sub_zero, entryDepth_one, le_refl, if_true, mem_lattice, ord_one] at hm
    norm_num at hm
    exact (not_le_of_gt zero_lt_one) hm
  refine ⟨fun i => Units.mk0 (x i) (hne i), (diagUnit_coset_iff F _ _).mpr hx, ?_⟩
  intro y hy
  have he := hu (fun i => y i) ((diagUnit_coset_iff F y g).mp hy)
  exact funext fun i => Units.ext (congrFun he i)

def quotientOneEquiv :
    (Fin 3 → (ResidueField F)ˣ) ≃ (I F ⧸ (U F 1 (by decide)).subgroupOf (I F)) :=
  cosetEquiv _ _ (diagUnit F) (diagUnit_mem F) (exists_unique_diagUnit F)

theorem index_I_one : (U F 1 (by decide)).relIndex (I F) = (residueCard F - 1)^3 := by
  letI := residueFieldFintype F
  rw [Subgroup.relIndex, Subgroup.index_eq_card, ← Nat.card_congr (quotientOneEquiv F),
    Nat.card_fun, Nat.card_fin, Nat.card_units, Nat.card_eq_fintype_card]
  rfl

/-- An arbitrary shift matrix identifies the next quotient with three additive digits. -/
def quotientStepEquiv (r : ℤ) (hr : 0 < r) (g : Group3 F) (hg : HasShift F r g) :
    (Fin 3 → ResidueField F) ≃
      (U F r hr ⧸ (U F (r+1) (by omega)).subgroupOf (U F r hr)) :=
  cosetEquiv _ _ (IwahoriCosets.rep F r hr g.val hg.1) (IwahoriCosets.rep_mem F r hr g.val hg.1)
    (IwahoriCosets.exists_unique_rep F r hr g.val hg.1 hg.2 g.mul_inv g.inv_mul)

theorem index_step_of_shift (r : ℤ) (hr : 0 < r) (g : Group3 F) (hg : HasShift F r g) :
    (U F (r+1) (by omega)).relIndex (U F r hr) = residueCard F ^ 3 := by
  letI := residueFieldFintype F
  rw [Subgroup.relIndex, Subgroup.index_eq_card,
    ← Nat.card_congr (quotientStepEquiv F r hr g hg), Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card]
  rfl

theorem index_step (r : ℤ) (hr : 0 < r) :
    (U F (r+1) (by omega)).relIndex (U F r hr) = residueCard F ^ 3 := by
  obtain ⟨t,ht⟩ := exists_ord_eq F 1
  let π := Units.mk0 t ((ord_ne_top_iff F).mp (by simp [ht]))
  exact index_step_of_shift F r hr (shift π ^ r) (by
    simpa only [mul_one] using (shift_layer π ht).zpow r)

/-- The index in the Iwahori is the size of the diagonal quotient
times one factor of `q³` for every further positive layer. -/
theorem index_U (m : ℕ) :
    (U F ((m:ℤ)+1) (by omega)).relIndex (I F) =
      (residueCard F - 1)^3 * residueCard F ^ (3*m) := by
  induction m with
  | zero => simpa using index_I_one F
  | succ m ih =>
    simp only [Nat.cast_succ]
    rw [← Subgroup.relIndex_mul_relIndex _ (U F ((m:ℤ)+1) (by omega)) _
      (U_antitone F _ _ (by omega)) (U_le_I F _ _), index_step, ih,
      Nat.mul_succ, pow_add]
    ring

end
end GL3LLC.IwahoriNormalizer
