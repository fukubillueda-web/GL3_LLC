import GL3LLC.CloseIwahoriLayer
import GL3LLC.CloseGroupQuotient

/-!
# Transport of lattice shifts and their congruence quotients

Each shift on one side has a matching invertible lift on the other.
The inverse is obtained by correcting an approximate inverse in the
first positive layer. Thus the compatible lifts form a group relation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet Section17IwahoriPowers IwahoriNormalizer IwahoriUnits
noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} {C : Proximity F L n}

namespace Layer

variable {r : ℤ} {g : Group3 F} {k : Group3 L} {Y : Mat L}

private theorem approx_inv (h : C.Layer r g.val Y) (hg : HasShift F r g) :
    ∃ Z : Mat L, C.Layer (-r) (g⁻¹).val Z ∧
      InIwahoriPower L (3*(n:ℤ)) (Y * Z - 1) := by
  obtain ⟨Z,hz⟩ := Layer.lift C hg.2
  have he := h.mul hz
  rw [add_neg_cancel,Units.mul_inv] at he
  exact ⟨Z,hz,by simpa only [zero_add] using he.symm.difference (Layer.one C.symm)⟩

theorem lift_unit (hn : 0 < n) (h : C.Layer r g.val Y) (hg : HasShift F r g) :
    ∃ k : Group3 L, k.val = Y ∧ HasShift L r k := by
  obtain ⟨Z,hz,he⟩ := approx_inv h hg
  have hd : 0 < 3*(n:ℤ) := by omega
  let u := oneAdd L _ hd (Y*Z-1) he
  have hu : u.val = Y*Z := by rw [show u.val = 1+(Y*Z-1) from rfl,add_sub_cancel]
  have hI : u ∈ I L := U_le_I L _ hd (oneAdd_mem L _ hd _ he)
  have hy : Y * (Z * (u⁻¹).val) = 1 := by rw [← mul_assoc,← hu,Units.mul_inv]
  let k : Group3 L := ⟨Y,Z * (u⁻¹).val,hy,mul_eq_one_comm.mp hy⟩
  refine ⟨k,rfl,h.symm.left_mem,?_⟩
  have hh := IwahoriTraceDual.mul_mem L hz.symm.left_mem ((mem_I L _).mp hI).2
  rw [neg_zero,add_zero] at hh
  exact hh

theorem inverse (h : C.Layer r g.val k.val) (hg : HasShift F r g) (hk : HasShift L r k) :
    C.Layer (-r) (g⁻¹).val (k⁻¹).val := by
  obtain ⟨Z,hz,he⟩ := approx_inv h hg
  apply hz.congr_right
  have hx := IwahoriTraceDual.mul_mem L hk.2 he
  rw [mul_sub,← mul_assoc,Units.inv_mul,one_mul,mul_one] at hx
  simpa only [neg_sub] using IwahoriUnits.neg_mem L hx

end Layer

/-- The comparison of shifts remembers the determinant order as an integer. -/
def Paired (C : Proximity F L n) (g : K F) (k : K L) : Prop :=
  ∃ r, HasShift F r g.val ∧ HasShift L r k.val ∧ C.Layer r g.val.val k.val.val

namespace Paired

variable {g g' : K F} {k k' : K L}

theorem symm (h : C.Paired g k) : C.symm.Paired k g := by
  obtain ⟨r,hg,hk,he⟩ := h
  exact ⟨r,hk,hg,he.symm⟩

theorem mul (h : C.Paired g k) (h' : C.Paired g' k') : C.Paired (g*g') (k*k') := by
  obtain ⟨r,hg,hk,he⟩ := h
  obtain ⟨s,hg',hk',he'⟩ := h'
  exact ⟨r+s,hg.mul hg',hk.mul hk',he.mul he'⟩

theorem inv (h : C.Paired g k) : C.Paired g⁻¹ k⁻¹ := by
  obtain ⟨r,hg,hk,he⟩ := h
  exact ⟨-r,hg.inv,hk.inv,he.inverse hg hk⟩

theorem one (C : Proximity F L n) : C.Paired 1 1 :=
  ⟨0,shift_one F,shift_one L,Layer.one C⟩

theorem pow (h : C.Paired g k) (i : ℕ) : C.Paired (g^i) (k^i) := by
  induction i with
  | zero => simpa only [pow_zero] using one C
  | succ i ih => simpa only [pow_succ] using ih.mul h

theorem zpow (h : C.Paired g k) (i : ℤ) : C.Paired (g^i) (k^i) := by
  cases i with
  | ofNat i => simpa using h.pow i
  | negSucc i => simpa only [Int.negSucc_eq,← Nat.cast_succ,zpow_neg,zpow_natCast] using (h.pow (i+1)).inv

theorem total (C : Proximity F L n) (hn : 0 < n) (g : K F) : ∃ k, C.Paired g k := by
  obtain ⟨r,hg⟩ := (mem_K F _).mp g.property
  obtain ⟨Y,hY⟩ := Layer.lift C hg.1
  obtain ⟨k,rfl,hk⟩ := hY.lift_unit hn hg
  exact ⟨⟨k,r,hk⟩,r,hg,hk,hY⟩

theorem degree (h : C.Paired g k) :
    (indexHom F g).toAdd = (indexHom L k).toAdd := by
  obtain ⟨r,hg,hk,_⟩ := h
  exact hg.order.trans hk.order.symm

theorem layer (h : C.Paired g k) {r : ℤ} (hg : HasShift F r g.val) :
    C.Layer r g.val.val k.val.val := by
  obtain ⟨s,hs,_,he⟩ := h
  rwa [hg.order.symm,hs.order]

theorem det (h : C.Paired g k) :
    C.Rel (Matrix.GeneralLinearGroup.det g.val) (Matrix.GeneralLinearGroup.det k.val) := by
  obtain ⟨r,hg,hk,he⟩ := h
  exact he.det_rel hg hk

theorem mem_I_iff (h : C.Paired g k) : g.val ∈ I F ↔ k.val ∈ I L := by
  rw [← indexHom_one_iff,← indexHom_one_iff,← Multiplicative.toAdd.injective.eq_iff,
    ← Multiplicative.toAdd.injective.eq_iff (a := indexHom L k),h.degree]

theorem mem_U_iff (h : C.Paired g k) (j : ℤ) (hj : 0 < j) (hjn : j ≤ 3*(n:ℤ)) :
    g.val ∈ U F j hj ↔ k.val ∈ U L j hj := by
  by_cases hg : g.val ∈ I F
  · exact ((h.layer ((mem_I F _).mp hg)).sub (Layer.one C)).mem_iff hj.le (by omega)
  · exact iff_of_false (fun t => hg (U_le_I F j hj t))
      (fun t => hg (h.mem_I_iff.mpr (U_le_I L j hj t)))

end Paired

variable (C)

def normalizerRelation (hn : 0 < n) : GroupRelation (K F) (K L) where
  rel := C.Paired
  mul := Paired.mul
  inv := Paired.inv
  total := Paired.total C hn
  onto k := by
    obtain ⟨g,h⟩ := Paired.total C.symm hn k
    exact ⟨g,h.symm⟩

def normalizerEquiv (hn : 0 < n) (j : ℤ) (hj : 0 < j) (hjn : j ≤ 3*(n:ℤ)) :
    ((K F) ⧸ (U F j hj).subgroupOf (K F)) ≃*
      ((K L) ⧸ (U L j hj).subgroupOf (K L)) :=
  (C.normalizerRelation hn).quotEquiv _ _ (fun h => Paired.mem_U_iff h j hj hjn)

theorem normalizerEquiv_apply (hn : 0 < n) (j : ℤ) (hj : 0 < j) (hjn : j ≤ 3*(n:ℤ))
    {g : K F} {k : K L} (h : C.Paired g k) :
    C.normalizerEquiv hn j hj hjn (QuotientGroup.mk g) = QuotientGroup.mk k :=
  (C.normalizerRelation hn).quotEquiv_apply _ _ _ h

end
end GL3LLC.CloseFields.Proximity
