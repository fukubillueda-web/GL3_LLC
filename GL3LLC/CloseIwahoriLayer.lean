import GL3LLC.CloseEntry

/-!
# Transport of all fractional Iwahori layers

The three-step filtration determines the denominator of each entry.
The precision in each rescaled entry is the full length of the given
truncated ring. The product, determinant and trace are controlled
without losing this precision.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet Section17IwahoriPowers IwahoriNormalizer IwahoriUnits
noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} {C : Proximity F L n}

def Layer (C : Proximity F L n) (r : ℤ) (X : Mat F) (Y : Mat L) : Prop :=
  ∀ i j, C.Entry (entryDepth r i j) (X i j) (Y i j)

namespace Layer

variable {r s : ℤ} {X X' : Mat F} {Y Y' : Mat L}

theorem symm (h : C.Layer r X Y) : C.symm.Layer r Y X :=
  fun i j => (h i j).symm

theorem zero (C : Proximity F L n) (r : ℤ) : C.Layer r 0 0 :=
  fun _ _ => Entry.zero _ _

theorem one (C : Proximity F L n) : C.Layer 0 1 1 := by
  intro i j
  rw [Matrix.one_apply,Matrix.one_apply]
  split_ifs with e
  · subst j
    rw [entryDepth_zero,if_neg (lt_irrefl _)]
    exact Entry.one _
  · exact Entry.zero _ _

theorem add (h : C.Layer r X Y) (h' : C.Layer r X' Y') :
    C.Layer r (X + X') (Y + Y') :=
  fun i j => (h i j).add (h' i j)

theorem sub (h : C.Layer r X Y) (h' : C.Layer r X' Y') :
    C.Layer r (X - X') (Y - Y') :=
  fun i j => (h i j).sub (h' i j)

theorem mul (h : C.Layer r X Y) (h' : C.Layer s X' Y') :
    C.Layer (r+s) (X * X') (Y * Y') := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Entry.sum
  intro k _
  exact ((h i k).mul (h' k j)).weaken (by unfold entryDepth; omega)

theorem weaken (h : C.Layer r X Y) (hs : s ≤ r) : C.Layer s X Y :=
  fun i j => (h i j).weaken (by unfold entryDepth; omega)

theorem left_mem (h : C.Layer r X Y) : InIwahoriPower F r X :=
  fun i j => (h i j).left_mem

theorem lift (C : Proximity F L n) (h : InIwahoriPower F r X) : ∃ Y, C.Layer r X Y := by
  choose v hv using fun i j => Entry.lift C (h i j)
  exact ⟨Matrix.of v,hv⟩

theorem mem_iff (h : C.Layer r X Y) (hs : r ≤ s) (hs' : s ≤ r + 3*(n:ℤ)) :
    InIwahoriPower F s X ↔ InIwahoriPower L s Y := by
  unfold InIwahoriPower
  refine forall_congr' fun i => forall_congr' fun j => ?_
  exact (h i j).mem_iff (by unfold entryDepth; omega) (by unfold entryDepth; omega)

theorem difference (h : C.Layer r X Y) (h' : C.Layer r X' Y) :
    InIwahoriPower F (r + 3*(n:ℤ)) (X-X') := by
  intro i j
  rw [Matrix.sub_apply,entryDepth_add_three_mul,add_comm]
  exact (h i j).difference (h' i j)

theorem zero_of_mem (C : Proximity F L n) (hx : InIwahoriPower F (r + 3*(n:ℤ)) X) :
    C.Layer r X 0 := by
  intro i j
  apply Entry.zero_of_mem
  rw [add_comm,← entryDepth_add_three_mul]
  exact hx i j

theorem congr_left (h : C.Layer r X Y) (hx : InIwahoriPower F (r + 3*(n:ℤ)) (X'-X)) :
    C.Layer r X' Y := by
  simpa only [sub_add_cancel,zero_add] using (zero_of_mem C hx).add h

theorem congr_right (h : C.Layer r X Y) (hy : InIwahoriPower L (r + 3*(n:ℤ)) (Y'-Y)) :
    C.Layer r X Y' := (h.symm.congr_left hy).symm

theorem trace (h : C.Layer r X Y) : C.Entry ((r+2)/3) X.trace Y.trace := by
  simp only [Matrix.trace,Matrix.diag_apply]
  apply Entry.sum
  intro i _
  simpa only [entryDepth,add_sub_cancel_right] using h i i

theorem trace_phase (h : C.Layer r X Y) (hr : 1 - 3*(n:ℤ) ≤ r)
    {ψ : LocalAddCharData F} {φ : LocalAddCharData L} (hc : C.CompatibleAdd ψ φ) :
    ψ.character X.trace = φ.character Y.trace :=
  h.trace.additive hc (by omega)

theorem det (h : C.Layer r X Y) : C.Entry r X.det Y.det := by
  have ht (i j k l a b : Fin 3) (he : i.val+k.val+a.val = j.val+l.val+b.val) :
      C.Entry r (X i j * X k l * X a b) (Y i j * Y k l * Y a b) :=
    (((h i j).mul (h k l)).mul (h a b)).weaken (triple_entryDepth_bound r _ _ _ _ _ _ he)
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  repeat' first | apply Entry.sub | apply Entry.add | exact ht _ _ _ _ _ _ (by decide)

theorem det_rel {g : Group3 F} {k : Group3 L} (h : C.Layer r g.val k.val)
    (hg : HasShift F r g) (hk : HasShift L r k) :
    C.Rel (Matrix.GeneralLinearGroup.det g) (Matrix.GeneralLinearGroup.det k) :=
  h.det.unit_coeff hg.det_order hk.det_order _ _ rfl rfl

end Layer

end
end GL3LLC.CloseFields.Proximity
