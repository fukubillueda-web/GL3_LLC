import GL3LLC.IwahoriTraceDual

/-!
# Positive Iwahori layers as subgroups of GL₃

Every matrix belongs to some fractional layer. For `g = 1 + X` with
`X` of positive depth, the identity `g⁻¹ = 1 - g⁻¹ X` raises a negative
lower bound on the depth of the inverse by at least one. Iterating gives
an integral inverse and then the full depth bound for `g⁻¹ - 1`.
-/

open LanglandsFirstMainLemma GL3LLC.Section17IwahoriPowers

namespace GL3LLC.IwahoriUnits

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem add_mem {r : ℤ} {X Y : Matrix (Fin 3) (Fin 3) F}
    (hX : InIwahoriPower F r X) (hY : InIwahoriPower F r Y) :
    InIwahoriPower F r (X + Y) :=
  fun i j => add_mem_lattice F (hX i j) (hY i j)

theorem sub_mem {r : ℤ} {X Y : Matrix (Fin 3) (Fin 3) F}
    (hX : InIwahoriPower F r X) (hY : InIwahoriPower F r Y) :
    InIwahoriPower F r (X - Y) :=
  fun i j => sub_mem_lattice F (hX i j) (hY i j)

theorem neg_mem {r : ℤ} {X : Matrix (Fin 3) (Fin 3) F} (hX : InIwahoriPower F r X) :
    InIwahoriPower F r (-X) :=
  fun i j => neg_mem_lattice F (hX i j)

theorem one_mem_order : InIwahoriPower F 0 1 := by
  intro i j
  rw [Matrix.one_apply]
  split
  · rename_i h
    subst j
    simp [entryDepth_zero]
  · simp

/-- The fractional Iwahori layers exhaust the matrix algebra. -/
theorem exists_layer (X : Matrix (Fin 3) (Fin 3) F) :
    ∃ n : ℕ, InIwahoriPower F (-(n : ℤ)) X := by
  have h (p : Fin 3 × Fin 3) : ∃ n : ℕ,
      X p.1 p.2 ∈ lattice F (entryDepth (-(n : ℤ)) p.1 p.2) := by
    by_cases hx : X p.1 p.2 = 0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hx)
    refine ⟨(2 - 3 * v).toNat, ?_⟩
    rw [mem_lattice, ← hv, WithTop.coe_le_coe]
    unfold entryDepth
    omega
  choose f hf using h
  obtain ⟨n, hn⟩ := Finite.bddAbove_range f
  refine ⟨n, fun i j => ?_⟩
  have hij : f (i, j) ≤ n := hn (Set.mem_range_self _)
  exact lattice_antitone F (show entryDepth (-(n : ℤ)) i j ≤
    entryDepth (-(f (i, j) : ℤ)) i j by unfold entryDepth; omega) (hf (i, j))

theorem order_of_sub_one {r : ℤ} (hr : 0 < r) {X : Matrix (Fin 3) (Fin 3) F}
    (hX : InIwahoriPower F r (X - 1)) : InIwahoriPower F 0 X := by
  simpa only [sub_add_cancel] using
    add_mem F (inIwahoriPower_antitone F hr.le hX) (one_mem_order F)

theorem mul_sub_one_mem {r : ℤ} (hr : 0 < r) {X Y : Matrix (Fin 3) (Fin 3) F}
    (hX : InIwahoriPower F r (X - 1)) (hY : InIwahoriPower F r (Y - 1)) :
    InIwahoriPower F r (X * Y - 1) := by
  have h := IwahoriTraceDual.mul_mem F (order_of_sub_one F hr hX) hY
  rw [zero_add, mul_sub, mul_one] at h
  simpa only [sub_add_sub_cancel] using add_mem F h hX

theorem inv_sub_one_mem {r : ℤ} (hr : 0 < r) {g : Matrix.GeneralLinearGroup (Fin 3) F}
    (hg : InIwahoriPower F r (g.val - 1)) :
    InIwahoriPower F r ((g⁻¹).val - 1) := by
  have hstep {d : ℤ} (hd : InIwahoriPower F d (g⁻¹).val) :
      InIwahoriPower F (d + r) ((g⁻¹).val - 1) := by
    have h := neg_mem F (IwahoriTraceDual.mul_mem F hd hg)
    rwa [mul_sub, Units.inv_mul, mul_one, neg_sub] at h
  have hint : InIwahoriPower F 0 (g⁻¹).val := by
    obtain ⟨n, hn⟩ := exists_layer F (g⁻¹).val
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      have h := inIwahoriPower_antitone F (show -(n : ℤ) ≤ -((n + 1 : ℕ) : ℤ) + r by omega)
        (hstep hn)
      simpa only [sub_add_cancel] using
        add_mem F h (inIwahoriPower_antitone F (by omega) (one_mem_order F))
  simpa only [zero_add] using hstep hint

/-- The subgroup of matrices congruent to the identity in layer `r`. -/
def U (r : ℤ) (hr : 0 < r) : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {g | InIwahoriPower F r (g.val - 1)}
  one_mem' := by
    change InIwahoriPower F r (1 - 1)
    rw [sub_self]
    intro i j
    simp
  mul_mem' := fun hg hu => mul_sub_one_mem F hr hg hu
  inv_mem' := fun hg => inv_sub_one_mem F hr hg

theorem mem_U (r : ℤ) (hr : 0 < r) (g : Matrix.GeneralLinearGroup (Fin 3) F) :
    g ∈ U F r hr ↔ InIwahoriPower F r (g.val - 1) := Iff.rfl

theorem U_antitone {r s : ℤ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) :
    U F s hs ≤ U F r hr :=
  fun _ hg => inIwahoriPower_antitone F hrs hg

/-- The matrix `1 + X` as a general linear group element. -/
noncomputable def oneAdd (r : ℤ) (hr : 0 < r) (X : Matrix (Fin 3) (Fin 3) F)
    (hX : InIwahoriPower F r X) : Matrix.GeneralLinearGroup (Fin 3) F :=
  (isUnit_one_add F hr hX).unit

@[simp]
theorem oneAdd_val (r : ℤ) (hr : 0 < r) (X : Matrix (Fin 3) (Fin 3) F)
    (hX : InIwahoriPower F r X) : (oneAdd F r hr X hX).val = 1 + X := rfl

@[simp]
theorem oneAdd_mem (r : ℤ) (hr : 0 < r) (X : Matrix (Fin 3) (Fin 3) F)
    (hX : InIwahoriPower F r X) : oneAdd F r hr X hX ∈ U F r hr := by
  rwa [mem_U, oneAdd_val, add_sub_cancel_left]

/-- Translation by the identity parametrizes the entire subgroup. -/
noncomputable def oneAddEquiv (r : ℤ) (hr : 0 < r) :
    {X : Matrix (Fin 3) (Fin 3) F // InIwahoriPower F r X} ≃ U F r hr where
  toFun X := ⟨oneAdd F r hr X.val X.property, oneAdd_mem F r hr _ _⟩
  invFun g := ⟨g.val.val - 1, g.property⟩
  left_inv X := Subtype.ext (add_sub_cancel_left 1 X.val)
  right_inv _ := Subtype.ext (Units.ext (add_sub_cancel _ _))

end GL3LLC.IwahoriUnits
