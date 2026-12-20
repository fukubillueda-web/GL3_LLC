import GL3LLC.ArtinBlocks
import GL3LLC.SegmentShapes
import GL3LLC.WeilDelignePlain

/-!
# Decomposition and the factors of actual three-dimensional parameters

Use the classical Frobenius-semisimple block theorem in dimension three,
with explicit linear identifications in every summand. Compute the factors
and the action of twisting from those identifications.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open LocalWeil

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def WDClass.standardL (d : WDClass F) (Φ : W F) (s : ℂ) : ℂ :=
  Quotient.lift (fun D : Parameter F => D.standardL Φ s)
    (fun _ _ h => Parameter.Isomorphic.standardL_eq h Φ s) d

def WDClass.eps (d : WDClass F) (Φ : W F) (ψ : LocalAddCharData F) (s : ℂ) : ℂ :=
  Quotient.lift (fun D : Parameter F => D.eps Φ ψ s)
    (fun _ _ h => Parameter.Isomorphic.eps_eq h Φ ψ s) d

namespace WBlock

def parameter : WBlock F → Parameter F
  | .line χ m => special χ m
  | .two r => ofTwo r
  | .three r => ofThree r

@[simp] theorem dim_parameter (b : WBlock F) : b.parameter.dim = b.dim := by
  cases b <;> simp [parameter,Block.dim]

theorem twist_parameter (b : WBlock F) (ν : ContinuousQuasiChar F) :
    (b.parameter.twist ν).Isomorphic (b.twist ν).parameter := by
  cases b with
  | line χ m => exact special_twist χ m ν
  | two r => exact ofTwo_twist r ν
  | three r => exact ofThree_twist r ν

end WBlock

/-- Direct sums of nonempty families. A leaf uses an isomorphism intertwining
both operators. An internal node gives a genuine linear splitting. -/
inductive Decomposes : Parameter F → Multiset (WBlock F) → Prop where
  | one {D : Parameter F} {b : WBlock F} (h : D.Isomorphic b.parameter) :
      Decomposes D {b}
  | cons {D A B : Parameter F} {b : WBlock F} {l : Multiset (WBlock F)}
      (h : D.Split A B) (ha : A.Isomorphic b.parameter) (hb : Decomposes B l) :
      Decomposes D (b ::ₘ l)

namespace Decomposes

variable {D : Parameter F} {l : Multiset (WBlock F)}

theorem dim (h : Decomposes D l) : D.dim = Block.total l := by
  induction h with
  | one h => rw [h.dim_eq]; simp [Block.total]
  | cons h ha _ ih => rw [h.dim_eq,ha.dim_eq,ih]; simp [Block.total]

theorem twist (h : Decomposes D l) (ν : ContinuousQuasiChar F) :
    Decomposes (D.twist ν) (l.map (fun b => b.twist ν)) := by
  induction h with
  | one h =>
    rw [Multiset.map_singleton]
    exact .one ((h.twist ν).trans (WBlock.twist_parameter _ ν))
  | cons h ha _ ih =>
    rw [Multiset.map_cons]
    exact .cons (h.twist ν) ((ha.twist ν).trans (WBlock.twist_parameter _ ν)) ih

theorem det (h : Decomposes D l) :
    D.det = (l.map (fun b : WBlock F => b.parameter.det)).prod := by
  induction h with
  | one h => simpa using h.det_eq
  | cons h ha _ ih => rw [h.det_eq,ha.det_eq,ih,Multiset.map_cons,Multiset.prod_cons]

theorem standardL (h : Decomposes D l) (Φ : W F) (s : ℂ) :
    D.standardL Φ s = (l.map (fun b : WBlock F => b.parameter.standardL Φ s)).prod := by
  induction h with
  | one h => simpa using h.standardL_eq Φ s
  | cons h ha _ ih =>
    rw [h.standardL_eq,ha.standardL_eq,ih,Multiset.map_cons,Multiset.prod_cons]

theorem eps (h : Decomposes D l) (Φ : W F) (ψ : LocalAddCharData F) (s : ℂ) :
    D.eps Φ ψ s = (l.map (fun b : WBlock F => b.parameter.eps Φ ψ s)).prod := by
  induction h with
  | one h => simpa using h.eps_eq Φ ψ s
  | cons h ha _ ih =>
    rw [h.eps_eq,ha.eps_eq,ih,Multiset.map_cons,Multiset.prod_cons]

end Decomposes

variable (F)

/-- Tate §§4.1.4–4.1.5, the classical decomposition for semisimple Weil
action with nilpotent monodromy, in dimension three. The centered convention
amounts to absorbing an unramified half-integral shift in the base character.
See also Henniart (1983) §2.7 and the sources in CitedInputSources. -/
axiom block_theorem :
    ∃ e : WD₃ F ≃ WData F, ∀ (D : Parameter F) (hd : D.dim = 3)
      (l : Multiset (WBlock F)), Decomposes D l ↔ (e ⟨D.cls,hd⟩).val = l

def blocks : WD₃ F ≃ WData F := (block_theorem F).choose

variable {F}

theorem blocks_spec (D : Parameter F) (hd : D.dim = 3) (l : Multiset (WBlock F)) :
    Decomposes D l ↔ (blocks F ⟨D.cls,hd⟩).val = l :=
  (block_theorem F).choose_spec D hd l

theorem blocks_twist (d : WD₃ F) (ν : ContinuousQuasiChar F) :
    blocks F (d.twist ν) = (blocks F d).twist ν := by
  obtain ⟨d,hd⟩ := d
  obtain ⟨D,rfl⟩ := Quotient.mk_surjective d
  have h := (blocks_spec D hd _).mpr rfl
  exact Subtype.ext ((blocks_spec (D.twist ν) hd _).mp (h.twist ν))

theorem blocks_det (d : WD₃ F) :
    d.val.det = ((blocks F d).val.map (fun b : WBlock F => b.parameter.det)).prod := by
  obtain ⟨d,hd⟩ := d
  obtain ⟨D,rfl⟩ := Quotient.mk_surjective d
  exact ((blocks_spec D hd _).mpr rfl).det

theorem blocks_standardL (d : WD₃ F) (Φ : W F) (s : ℂ) :
    d.val.standardL Φ s =
      ((blocks F d).val.map (fun b : WBlock F => b.parameter.standardL Φ s)).prod := by
  obtain ⟨d,hd⟩ := d
  obtain ⟨D,rfl⟩ := Quotient.mk_surjective d
  exact ((blocks_spec D hd _).mpr rfl).standardL Φ s

theorem blocks_eps (d : WD₃ F) (Φ : W F) (ψ : LocalAddCharData F) (s : ℂ) :
    d.val.eps Φ ψ s =
      ((blocks F d).val.map (fun b : WBlock F => b.parameter.eps Φ ψ s)).prod := by
  obtain ⟨d,hd⟩ := d
  obtain ⟨D,rfl⟩ := Quotient.mk_surjective d
  exact ((blocks_spec D hd _).mpr rfl).eps Φ ψ s

def irreducible (r : RankThree.WeilClass F) : WD₃ F :=
  ⟨(ofThree r).cls, ofThree_dim r⟩

theorem blocks_irreducible (r : RankThree.WeilClass F) :
    blocks F (irreducible r) = Blocks.single r := by
  apply Subtype.ext
  exact (blocks_spec _ (ofThree_dim r) {Block.three r}).mp (.one (.refl _))

end
end GL3LLC.Full
