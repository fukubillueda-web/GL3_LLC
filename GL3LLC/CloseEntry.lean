import GL3LLC.CloseMultiplicative
import GL3LLC.IwahoriQuotient

/-!
# Matching entries in arbitrary fractional lattices

After division by corresponding powers of the two marked uniformizers,
compare the integral entries in the common length-n quotient. This
keeps track of precision even for the entries below the diagonal,
which carry an extra uniformizer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet Section17IwahoriPowers IwahoriNormalizer IwahoriUnits
noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} {C : Proximity F L n}

def Entry (C : Proximity F L n) (d : ℤ) (x : F) (y : L) : Prop :=
  ∃ (u : ringOfIntegers F) (v : ringOfIntegers L),
    x = (C.left:F)^d * (u:F) ∧ y = (C.right:L)^d * (v:L) ∧
    C.iso (reduce F n u) = reduce L n v

namespace Entry

variable {a b : ℤ} {x x' : F} {y y' : L}

theorem symm (h : C.Entry a x y) : C.symm.Entry a y x := by
  obtain ⟨u,v,hx,hy,he⟩ := h
  exact ⟨v,u,hy,hx,C.iso.symm_apply_eq.mpr he.symm⟩

theorem zero (C : Proximity F L n) (a : ℤ) : C.Entry a 0 0 :=
  ⟨0,0,by simp, by simp, by simp⟩

theorem one (C : Proximity F L n) : C.Entry 0 1 1 :=
  ⟨1,1,by simp, by simp, by simp⟩

theorem zpow (C : Proximity F L n) (a : ℤ) :
    C.Entry a ((C.left:F)^a) ((C.right:L)^a) := ⟨1,1,by simp,by simp,by simp⟩

theorem add (h : C.Entry a x y) (h' : C.Entry a x' y') :
    C.Entry a (x+x') (y+y') := by
  obtain ⟨u,v,rfl,rfl,he⟩ := h
  obtain ⟨s,t,rfl,rfl,hf⟩ := h'
  exact ⟨u+s,v+t,by simp [mul_add],by simp [mul_add],by simp [he,hf]⟩

theorem sub (h : C.Entry a x y) (h' : C.Entry a x' y') :
    C.Entry a (x-x') (y-y') := by
  obtain ⟨u,v,rfl,rfl,he⟩ := h
  obtain ⟨s,t,rfl,rfl,hf⟩ := h'
  exact ⟨u-s,v-t,by simp [mul_sub],by simp [mul_sub],by simp [he,hf]⟩

theorem mul (h : C.Entry a x y) (h' : C.Entry b x' y') :
    C.Entry (a+b) (x*x') (y*y') := by
  obtain ⟨u,v,rfl,rfl,he⟩ := h
  obtain ⟨s,t,rfl,rfl,hf⟩ := h'
  refine ⟨u*s,v*t,?_,?_,by simp [he,hf]⟩
  · rw [zpow_add₀ (show (C.left:F) ≠ 0 from C.leftUnit.ne_zero),mul_mul_mul_comm]
    rfl
  · rw [zpow_add₀ (show (C.right:L) ≠ 0 from C.rightUnit.ne_zero),mul_mul_mul_comm]
    rfl

theorem weaken (h : C.Entry a x y) (hle : b ≤ a) : C.Entry b x y := by
  obtain ⟨k,rfl⟩ := Int.le.dest hle
  obtain ⟨u,v,rfl,rfl,he⟩ := h
  refine ⟨C.left^k*u,C.right^k*v,?_,?_,by simp [C.uniformizer,he]⟩
  · rw [zpow_add₀ (show (C.left:F) ≠ 0 from C.leftUnit.ne_zero),zpow_natCast,mul_assoc]
    rfl
  · rw [zpow_add₀ (show (C.right:L) ≠ 0 from C.rightUnit.ne_zero),zpow_natCast,mul_assoc]
    rfl

theorem sum {ι : Type} {f : ι → F} {g : ι → L} (s : Finset ι)
    (h : ∀ i ∈ s, C.Entry a (f i) (g i)) :
    C.Entry a (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero C a
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem left_mem (h : C.Entry a x y) : x ∈ lattice F a := by
  obtain ⟨u,_,hx,_⟩ := h
  rw [lattice_eq_uniformizer_zpow_smul F ((ord_eq_one_iff_isUniformizer F _).mp C.ord_left),
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨_,(mem_lattice_zero_iff F).mpr u.property,hx.symm⟩

theorem lift (C : Proximity F L n) (hx : x ∈ lattice F a) : ∃ y, C.Entry a x y := by
  rw [lattice_eq_uniformizer_zpow_smul F ((ord_eq_one_iff_isUniformizer F _).mp C.ord_left),
    Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨z,hz,he⟩ := hx
  let u : ringOfIntegers F := ⟨z,(mem_lattice_zero_iff F).mp hz⟩
  obtain ⟨v,hv⟩ := reduce_surjective L n (C.iso (reduce F n u))
  exact ⟨_,u,v,he.symm,rfl,hv.symm⟩

private theorem shifted_mem {u : ringOfIntegers F} (C : Proximity F L n) (a : ℤ) (d : ℕ) :
    (C.left:F)^a * (u:F) ∈ lattice F (a+d) ↔ (u:F) ∈ lattice F (d:ℤ) := by
  have hn : (C.left:F) ≠ 0 := C.leftUnit.ne_zero
  have ho : ord F ((C.left:F)^a) = (a:WithTop ℤ) := by
    rw [ord_zpow, C.ord_left]
    cases a with
    | ofNat k => simp
    | negSucc k => rw [negSucc_zsmul]; simp [Int.negSucc_eq]
  rw [← div_mem_lattice_iff F _ _ a (d:ℤ) ho,mul_div_cancel_left₀ _ (zpow_ne_zero _ hn)]

theorem mem_iff (h : C.Entry a x y) (hle : a ≤ b) (hle' : b ≤ a + (n:ℤ)) :
    x ∈ lattice F b ↔ y ∈ lattice L b := by
  obtain ⟨u,v,rfl,rfl,he⟩ := h
  obtain ⟨d,rfl⟩ := Int.le.dest hle
  rw [shifted_mem C,show C.right = C.symm.left from rfl,shifted_mem C.symm]
  exact C.lattice_iff he (by omega)

theorem difference (h : C.Entry a x y) (h' : C.Entry a x' y) :
    x-x' ∈ lattice F (a+(n:ℤ)) := by
  apply ((h.sub h').mem_iff (by omega) le_rfl).mpr
  simp

theorem zero_of_mem (C : Proximity F L n) (hx : x ∈ lattice F (a+(n:ℤ))) :
    C.Entry a x 0 := by
  obtain ⟨u,_,he,_,_⟩ := (lift C (lattice_antitone F (by omega : a ≤ a + (n:ℤ)) hx)).choose_spec
  rw [he,shifted_mem C] at hx
  refine ⟨u,0,he,by simp,?_⟩
  have hz : reduce F n u = 0 := by
    rw [← map_zero (reduce F n),reduce_eq_iff]
    simpa using hx
  rw [hz,map_zero,map_zero]

theorem additive {ψ : LocalAddCharData F} {φ : LocalAddCharData L}
    (h : C.Entry a x y) (had : C.CompatibleAdd ψ φ) (ha : 1 - (n:ℤ) ≤ a) :
    ψ.character x = φ.character y := by
  obtain ⟨u,v,rfl,rfl,he⟩ := h.weaken ha
  exact had u v he

theorem unit_coeff (h : C.Entry a x y) (hx : ord F x = (a:WithTop ℤ))
    (hy : ord L y = (a:WithTop ℤ))
    (u : Fˣ) (v : Lˣ) (hu : (u:F) = x) (hv : (v:L) = y) : C.Rel u v := by
  obtain ⟨s,t,hx',hy',he⟩ := h
  refine ⟨a,s,t,?_,?_,hu.trans hx',hv.trans hy',he⟩
  · rw [← IsLocalRing.residue_ne_zero_iff_isUnit,ne_eq,residueMap_eq_zero_iff,
      ← Nat.cast_one (R := ℤ),← shifted_mem C a 1,← hx',mem_lattice,hx,WithTop.coe_le_coe]
    omega
  · rw [← IsLocalRing.residue_ne_zero_iff_isUnit,ne_eq,residueMap_eq_zero_iff,
      ← Nat.cast_one (R := ℤ),← shifted_mem C.symm a 1,show C.symm.left = C.right from rfl,← hy',mem_lattice,hy,
      WithTop.coe_le_coe]
    omega

end Entry

end
end GL3LLC.CloseFields.Proximity
