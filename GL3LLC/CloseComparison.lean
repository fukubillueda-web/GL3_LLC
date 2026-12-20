import GL3LLC.SupercuspidalAll
import GL3LLC.DeligneHenniartLarge
import GL3LLC.CloseTwistedTypes
import GL3LLC.CloseLaurent

/-!
# Sharp close-fields comparison at twice the break

The implication from a match on the second field uses only comparison
at the indicated level, the large twist formulas and the determinant.
The two fields need not both be of equal characteristic.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields

open RankThree
noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ}

abbrev WeilWindow (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :=
  {r : WeilClass F // r.swan < 3*n}

namespace Proximity

variable (C : Proximity F L n)

/-- The three conclusions of Deligne's close-fields equivalence at n. -/
def Transport (e : WeilWindow F n ≃ WeilWindow L n) : Prop :=
  (∀ r, (e r).val.swan = r.val.swan) ∧
  (∀ r x y, C.Rel x y → r.val.det x = (e r).val.det y) ∧
  ∀ (ψ : LocalAddCharData F) (φ : LocalAddCharData L),
    ψ.conductor = -1 → φ.conductor = -1 → C.CompatibleAdd ψ φ →
    ∀ (r) (ν : ContinuousQuasiChar F) (η : ContinuousQuasiChar L),
      (canonicalLocalQuasiCharData F ν).conductor ≤ n →
      (canonicalLocalQuasiCharData L η).conductor ≤ n → C.Compatible ν η →
      ∀ s : ℂ, (r.val.twist ν).eps ψ s = ((e r).val.twist η).eps φ s

theorem exists_transport (hn : 0 < n) :
    ∃ e : WeilWindow F n ≃ WeilWindow L n, C.Transport e := deligne C hn

variable [CharP (ResidueField F) 3]

/-- Pull a given equal-characteristic match back across the fixed
triple. Above the window even the twisting character stays over F. -/
theorem match_of_transfer (a : AutoClass F) (b : AutoClass L)
    (hp : ¬ 3 ∣ a.swan) (hbound : 2*a.swan < 3*n) (hb : b.swan = a.swan)
    (hf : C.AutoFactors a b) (e : WeilWindow F n ≃ WeilWindow L n) (he : C.Transport e)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hadd : C.CompatibleAdd ψ φ)
    (r : WeilWindow F n) (h : Match φ b (e r).val) :
    Match ψ a r.val := by
  have hn : 0 < n := by omega
  have hs : r.val.swan = a.swan := (he.1 r).symm.trans ((h.swan hφ).trans hb)
  have hd : a.Scalar r.val.det := by
    apply (AutoClass.scalar_iff_scalarAt _ _).mpr
    intro x
    obtain ⟨y,hxy⟩ := C.exists_rel hn x
    apply (hf.1 x y _ hxy).mpr
    rw [he.2.1 r x y hxy]
    exact (AutoClass.scalar_iff_scalarAt _ _).mp h.1 y
  refine ⟨hd, fun ν s => ?_⟩
  by_cases hν : (canonicalLocalQuasiCharData F ν).conductor ≤ n
  · obtain ⟨η,heq,hνη⟩ := C.exists_compatible hn ν hν
    have hη := heq.le.trans hν
    exact (he.2.2 ψ φ hψ hφ hadd r ν η hν hη hνη s).trans ((h.2 η s).trans
      (hf.2 ψ φ hψ hφ hadd ν η hν hη hνη s).symm)
  · exact large_twist_match (ringChar.eq _ 3) ψ hψ a r.val hp hd hs
      (canonicalLocalQuasiCharData F ν) (by omega) s

theorem inverse_match (a : AutoClass F) (b : AutoClass L)
    (hp : ¬ 3 ∣ a.swan) (hbound : 2*a.swan < 3*n) (hb : b.swan = a.swan)
    (hf : C.AutoFactors a b) (e : WeilWindow F n ≃ WeilWindow L n) (he : C.Transport e)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hadd : C.CompatibleAdd ψ φ)
    (r : WeilClass L) (h : Match φ b r) :
    ∃ hr : r.swan < 3*n, Match ψ a (e.symm ⟨r,hr⟩).val := by
  have hr : r.swan < 3*n := by rw [h.swan hφ,hb]; omega
  refine ⟨hr, C.match_of_transfer a b hp hbound hb hf e he ψ φ hψ hφ hadd _ ?_⟩
  rw [e.apply_symm_apply]
  exact h

/-- The equivalence may be fixed before choosing the representation or
the additive character. -/
theorem transported_match [CharP L 3] (a : AutoClass F) (b : AutoClass L)
    (hp : ¬ 3 ∣ a.swan) (hbound : 2*a.swan < 3*n) (hb : b.swan = a.swan)
    (hf : C.AutoFactors a b) (e : WeilWindow F n ≃ WeilWindow L n) (he : C.Transport e)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    ∃ (φ : LocalAddCharData L) (r : WeilWindow F n),
      φ.conductor = -1 ∧ C.CompatibleAdd ψ φ ∧ Match φ b (e r).val ∧ Match ψ a r.val := by
  obtain ⟨φ,hφ,hadd⟩ := C.exists_compatibleAdd (by omega) ψ hψ
  have hpos : 0 < b.swan := by rw [hb]; exact Nat.pos_of_ne_zero fun h => hp (by simp [h])
  obtain ⟨s,hs⟩ := equal_positive φ hφ C.rightUnit C.ord_rightUnit b hpos
  obtain ⟨hr,h⟩ := C.inverse_match a b hp hbound hb hf e he ψ φ hψ hφ hadd s hs
  refine ⟨φ,e.symm ⟨s,hr⟩,hφ,hadd,?_,h⟩
  rw [e.apply_symm_apply]
  exact hs

end Proximity

def sharpLevel (m : ℕ) := 2*m/3 + 1

theorem sharp_bounds (m : ℕ) (e : ℤ) (h : 2*(m:ℤ) < 3*e) :
    0 < sharpLevel m ∧ (sharpLevel m : ℤ) ≤ e ∧ 2*m < 3*sharpLevel m := by
  unfold sharpLevel
  omega

section Mixed

variable [CharZero F] [CharP (ResidueField F) 3] (e : ℤ) (he : 0 < e)
    (h3 : ord F (3 : F) = (e : WithTop ℤ))
    (π : ringOfIntegers F) (hπ : (ValuativeRel.valuation F).IsUniformizer (π : F))
    (a : AutoClass F) (h : 2*(a.swan:ℤ) < 3*e)

/-- The specific level and the specific pointed isomorphism of the appendix. -/
def sharpProximity : Proximity F (LaurentSeries (ResidueField F)) (sharpLevel a.swan) :=
  laurentProximity F e he h3 _ (sharp_bounds _ e h).1 (sharp_bounds _ e h).2.1 π hπ

/-- Proposition (close-fields-comparison) with both transported classes.
The preceding inverse_match proves the assertion for any supplied
matching parameter on the Laurent series side. -/
theorem small_conductor_comparison (hp : ¬ 3 ∣ a.swan)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    let n := sharpLevel a.swan
    let C := sharpProximity e he h3 π hπ a h
    ∃ (g : WeilWindow F n ≃ WeilWindow (LaurentSeries (ResidueField F)) n)
      (b : AutoClass (LaurentSeries (ResidueField F)))
      (φ : LocalAddCharData (LaurentSeries (ResidueField F))) (r : WeilWindow F n),
      C.Transport g ∧ b.swan = a.swan ∧ C.AutoFactors a b ∧ C.TypeTransfer a.swan a b ∧
      φ.conductor = -1 ∧ C.CompatibleAdd ψ φ ∧ Match φ b (g r).val ∧ Match ψ a r.val := by
  let C := sharpProximity e he h3 π hπ a h
  obtain ⟨hn,_,hlim⟩ := sharp_bounds _ e h
  haveI : CharP (ResidueField (LaurentSeries (ResidueField F))) 3 :=
    residue_three (RingEquiv.refl (Trunc (LaurentSeries (ResidueField F)) 1)) (by decide)
  obtain ⟨g,hg⟩ := C.exists_transport hn
  obtain ⟨b,hb,hf,ht⟩ := C.finite_type_transport a.swan (by omega) hp a rfl
  obtain ⟨φ,r,H⟩ := C.transported_match a b hp hlim hb hf g hg ψ hψ
  exact ⟨g,b,φ,r,hg,hb,hf,ht,H⟩

end Mixed
end
end GL3LLC.CloseFields
