import GL3LLC.CloseIwahoriLayer

/-!
# Transport of quotients of the standard Iwahori order

Each positive layer is a two-sided ideal in the order. The entrywise
comparison at layer zero preserves multiplication and addition, and
identifies congruence modulo every layer within the comparison window.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open GodementJacquet Section17IwahoriPowers

namespace IwahoriNormalizer

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The standard upper Iwahori order in the matrix ring. -/
def orderRing : Subring (Mat F) where
  carrier := {X | InIwahoriPower F 0 X}
  zero_mem' := fun _ _ => zero_mem _
  one_mem' := IwahoriUnits.one_mem_order F
  add_mem' := fun hx hy => IwahoriUnits.add_mem F hx hy
  neg_mem' := fun hx => IwahoriUnits.neg_mem F hx
  mul_mem' := by
    intro X Y hx hy
    exact IwahoriTraceDual.mul_mem F (r := 0) (s := 0) hx hy

theorem mem_orderRing (X : Mat F) :
    X ∈ orderRing F ↔ InIwahoriPower F 0 X := Iff.rfl

/-- The ideal given by a positive Iwahori layer. -/
def orderIdeal (J : ℤ) (_hJ : 0 < J) : Ideal (orderRing F) where
  carrier := {X | InIwahoriPower F J X.val}
  zero_mem' := fun _ _ => zero_mem _
  add_mem' := fun hx hy => IwahoriUnits.add_mem F hx hy
  smul_mem' := by
    intro X Y hy
    change InIwahoriPower F J (X.val * Y.val)
    simpa only [zero_add] using IwahoriTraceDual.mul_mem F
      ((mem_orderRing F _).mp X.property) (show InIwahoriPower F J Y.val from hy)

theorem mem_orderIdeal (J : ℤ) (hJ : 0 < J) (X : orderRing F) :
    X ∈ orderIdeal F J hJ ↔ InIwahoriPower F J X.val := Iff.rfl

instance orderIdeal_twoSided (J : ℤ) (hJ : 0 < J) :
    (orderIdeal F J hJ).IsTwoSided where
  mul_mem_of_left := by
    intro X Y hx
    change InIwahoriPower F J (X.val * Y.val)
    simpa only [add_zero] using IwahoriTraceDual.mul_mem F
      ((mem_orderIdeal F J hJ _).mp hx) ((mem_orderRing F _).mp Y.property)

end IwahoriNormalizer

namespace CloseFields.Proximity

open IwahoriNormalizer

noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} (C : Proximity F L n)
  (J : ℤ) (hJ : 0 < J) (hlim : J ≤ 3*(n:ℤ))

local notation "QF" => orderRing F ⧸ orderIdeal F J hJ
local notation "QL" => orderRing L ⧸ orderIdeal L J hJ
local notation "qF" => Ideal.Quotient.mk (orderIdeal F J hJ)
local notation "qL" => Ideal.Quotient.mk (orderIdeal L J hJ)

include hlim in
/-- The two congruences agree on paired order elements. -/
theorem order_eq_iff {X X' : orderRing F} {Y Y' : orderRing L}
    (h : C.Layer 0 X.val Y.val) (h' : C.Layer 0 X'.val Y'.val) :
    qF X = qF X' ↔ qL Y = qL Y' := by
  rw [Ideal.Quotient.eq, Ideal.Quotient.eq]
  exact (h.sub h').mem_iff hJ.le (by omega)

private theorem exists_order_pair (x : QF) :
    ∃ (X : orderRing F) (Y : orderRing L), C.Layer 0 X.val Y.val ∧ qF X = x := by
  obtain ⟨X,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Y,hY⟩ := Layer.lift C ((mem_orderRing F _).mp X.property)
  exact ⟨X,⟨Y,hY.symm.left_mem⟩,hY,rfl⟩

private def orderImage (x : QF) : QL :=
  qL (C.exists_order_pair J hJ x).choose_spec.choose

include hlim in
private theorem orderImage_apply {X : orderRing F} {Y : orderRing L}
    (h : C.Layer 0 X.val Y.val) : C.orderImage J hJ (qF X) = qL Y := by
  have he := (C.exists_order_pair J hJ (qF X)).choose_spec.choose_spec
  exact (C.order_eq_iff J hJ hlim he.1 h).mp he.2

include hlim in
private theorem orderImage_left (x : QF) :
    C.symm.orderImage J hJ (C.orderImage J hJ x) = x := by
  obtain ⟨X,Y,h,rfl⟩ := C.exists_order_pair J hJ x
  rw [C.orderImage_apply J hJ hlim h, C.symm.orderImage_apply J hJ hlim h.symm]

/-- Isomorphism of the two order rings modulo their positive layers. -/
def orderEquiv : QF ≃+* QL where
  toFun := C.orderImage J hJ
  invFun := C.symm.orderImage J hJ
  left_inv := C.orderImage_left J hJ hlim
  right_inv := C.symm.orderImage_left J hJ hlim
  map_mul' x x' := by
    obtain ⟨X,Y,h,rfl⟩ := C.exists_order_pair J hJ x
    obtain ⟨X',Y',h',rfl⟩ := C.exists_order_pair J hJ x'
    rw [C.orderImage_apply J hJ hlim h, C.orderImage_apply J hJ hlim h']
    exact C.orderImage_apply J hJ hlim (X := X*X') (Y := Y*Y') (h.mul h')
  map_add' x x' := by
    obtain ⟨X,Y,h,rfl⟩ := C.exists_order_pair J hJ x
    obtain ⟨X',Y',h',rfl⟩ := C.exists_order_pair J hJ x'
    rw [C.orderImage_apply J hJ hlim h, C.orderImage_apply J hJ hlim h']
    exact C.orderImage_apply J hJ hlim (X := X+X') (Y := Y+Y') (h.add h')

theorem orderEquiv_apply {X : orderRing F} {Y : orderRing L}
    (h : C.Layer 0 X.val Y.val) : C.orderEquiv J hJ hlim (qF X) = qL Y :=
  C.orderImage_apply J hJ hlim h

@[simp] theorem orderEquiv_symm :
    (C.orderEquiv J hJ hlim).symm = C.symm.orderEquiv J hJ hlim := rfl

end
end CloseFields.Proximity
end GL3LLC
