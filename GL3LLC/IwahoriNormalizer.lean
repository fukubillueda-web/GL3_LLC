import GL3LLC.IwahoriFourier
import GL3LLC.IwahoriPlane

/-!
# Integer shifts of the standard Iwahori filtration

A unit of layer r with inverse of layer −r carries each lattice to the
lattice shifted by r. The determinant detects r. These matrices form
the subgroup used for the regular compact inductions.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def HasShift (r : ℤ) (g : Group3 F) : Prop :=
  InIwahoriPower F r g.val ∧ InIwahoriPower F (-r) (g⁻¹).val

theorem shift_one : HasShift F 0 1 :=
  ⟨one_mem_order F, by rw [neg_zero,inv_one]; exact one_mem_order F⟩

variable {F} {g h : Group3 F} {r s : ℤ}

theorem HasShift.inv (hg : HasShift F r g) : HasShift F (-r) g⁻¹ :=
  ⟨hg.2,by rw [neg_neg,inv_inv]; exact hg.1⟩

theorem HasShift.mul (hg : HasShift F r g) (hh : HasShift F s h) : HasShift F (r+s) (g*h) := by
  refine ⟨IwahoriTraceDual.mul_mem F hg.1 hh.1,?_⟩
  rw [mul_inv_rev,neg_add_rev]
  exact IwahoriTraceDual.mul_mem F hh.2 hg.2

theorem HasShift.pow (hg : HasShift F r g) (n : ℕ) : HasShift F (n*r) (g^n) := by
  induction n with
  | zero => simpa using shift_one F
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hg

theorem HasShift.zpow (hg : HasShift F r g) (i : ℤ) : HasShift F (i*r) (g^i) := by
  cases i with
  | ofNat n => simpa using hg.pow n
  | negSucc n =>
    rw [Int.negSucc_eq,neg_mul,zpow_neg,← Nat.cast_succ,zpow_natCast]
    exact (hg.pow _).inv

theorem order_mul (x y : Fˣ) : unitOrder F (x*y) = unitOrder F x + unitOrder F y := by
  apply WithTop.coe_injective
  rw [WithTop.coe_add, ← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder,
    ← ord_coe_eq_unitOrder, Units.val_mul, ord_mul]

theorem order_inv (x : Fˣ) : unitOrder F x⁻¹ = -unitOrder F x := by
  have h := order_mul x x⁻¹
  have h' := order_mul (1:Fˣ) 1
  rw [mul_inv_cancel] at h
  rw [one_mul] at h'
  omega

theorem HasShift.order (hg : HasShift F r g) :
    unitOrder F (Matrix.GeneralLinearGroup.det g) = r := by
  have aux (j : ℤ) (x : Group3 F) (hx : HasShift F j x) :
      j ≤ unitOrder F (Matrix.GeneralLinearGroup.det x) := by
    have h := det_mem_lattice F hx.1
    rw [mem_lattice] at h
    change (j : WithTop ℤ) ≤ ord F (Matrix.GeneralLinearGroup.det x : F) at h
    rwa [ord_coe_eq_unitOrder,WithTop.coe_le_coe] at h
  have h := aux _ _ hg.inv
  rw [map_inv,order_inv] at h
  exact le_antisymm (neg_le_neg_iff.mp h) (aux _ _ hg)

theorem HasShift.det_order (hg : HasShift F r g) :
    ord F g.val.det = (r : WithTop ℤ) := by
  change ord F (Matrix.GeneralLinearGroup.det g : F) = _
  rw [ord_coe_eq_unitOrder,hg.order]

theorem HasShift.conj (hg : HasShift F r g) {X : Mat F} (hx : InIwahoriPower F s X) :
    InIwahoriPower F s (g.val * X * (g⁻¹).val) := by
  simpa using IwahoriTraceDual.mul_mem F (IwahoriTraceDual.mul_mem F hg.1 hx) hg.2

theorem HasShift.conj_U (hg : HasShift F r g) (hs : 0 < s) (hh : h ∈ U F s hs) :
    g * h * g⁻¹ ∈ U F s hs := by
  rw [mem_U] at hh ⊢
  simpa only [mul_sub,sub_mul,mul_one,Units.val_mul,Units.mul_inv] using hg.conj hh

variable (F)

def K : Subgroup (Group3 F) where
  carrier := {g | ∃ r : ℤ, HasShift F r g}
  one_mem' := ⟨0,shift_one F⟩
  mul_mem' := by rintro _ _ ⟨r,hg⟩ ⟨s,hh⟩; exact ⟨_,hg.mul hh⟩
  inv_mem' := by rintro _ ⟨r,hg⟩; exact ⟨_,hg.inv⟩

def I : Subgroup (Group3 F) where
  carrier := {g | HasShift F 0 g}
  one_mem' := shift_one F
  mul_mem' := by
    intro g h hg hh
    change HasShift F 0 (g*h)
    simpa only [add_zero] using HasShift.mul (r := 0) (s := 0) hg hh
  inv_mem' := by
    intro g hg
    change HasShift F 0 g⁻¹
    simpa only [neg_zero] using HasShift.inv (r := 0) hg

theorem mem_I (g : Group3 F) : g ∈ I F ↔ HasShift F 0 g := Iff.rfl

theorem mem_K (g : Group3 F) : g ∈ K F ↔ ∃ r : ℤ, HasShift F r g := Iff.rfl

theorem I_le_K : I F ≤ K F := fun _ h => ⟨0,h⟩

theorem U_le_I (s : ℤ) (hs : 0 < s) : U F s hs ≤ I F := by
  intro g hg
  exact ⟨order_of_sub_one F hs ((mem_U F s hs _).mp hg),
    by rw [neg_zero]; exact order_of_sub_one F hs ((mem_U F s hs _).mp ((U F s hs).inv_mem hg))⟩

theorem U_le_K (s : ℤ) (hs : 0 < s) : U F s hs ≤ K F :=
  (U_le_I F s hs).trans (I_le_K F)

instance normal_U (s : ℤ) (hs : 0 < s) : ((U F s hs).subgroupOf (K F)).Normal where
  conj_mem h hh g := by
    obtain ⟨r,hr⟩ := (mem_K F g).mp g.property
    exact hr.conj_U hs (show h.val ∈ U F s hs from hh)

end GL3LLC.IwahoriNormalizer
