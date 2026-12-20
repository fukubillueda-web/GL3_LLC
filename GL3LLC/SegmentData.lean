import GL3LLC.RankTwoClasses
import GL3LLC.AllAutomorphicClasses
import GL3LLC.SpecialParameter

/-!
# The two spaces of segment data of total dimension three

A block of length greater than one must be based on a character.
The natural number in the character constructor is one less than the
length. Multiplicities are retained by using multisets.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

inductive Block (T U : Type 1) where
  | line (χ : ContinuousQuasiChar F) (m : ℕ)
  | two (r : T)
  | three (r : U)

abbrev WBlock := Block F (RankTwo.WeilClass F) (RankThree.WeilClass F)
abbrev ABlock := Block F (RankTwo.AutoClass F) (RankThree.AutoClass F)

variable {F} {T U T' U' : Type 1}

namespace Block

def dim : Block F T U → ℕ
  | .line _ m => m+1
  | .two _ => 2
  | .three _ => 3

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem pos (b : Block F T U) : 0 < b.dim := by cases b <;> simp [dim]

def map (c : ContinuousQuasiChar F → ContinuousQuasiChar F)
    (f : T → T') (g : U → U') : Block F T U → Block F T' U'
  | .line χ m => .line (c χ) m
  | .two r => .two (f r)
  | .three r => .three (g r)

variable (c : ContinuousQuasiChar F → ContinuousQuasiChar F)
  (f : T → T') (g : U → U')

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
@[simp] theorem dim_map (b : Block F T U) : (b.map c f g).dim = b.dim := by
  cases b <;> rfl

def equiv (f : T ≃ T') (g : U ≃ U') : Block F T U ≃ Block F T' U' where
  toFun := map id f g
  invFun := map id f.symm g.symm
  left_inv b := by cases b <;> simp [map]
  right_inv b := by cases b <;> simp [map]

def total (l : Multiset (Block F T U)) : ℕ := (l.map dim).sum

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
@[simp] theorem total_map (l : Multiset (Block F T U)) :
    total (l.map (map c f g)) = total l := by
  simp [total,Multiset.map_map]

end Block

def Blocks (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T U : Type 1) :=
  {l : Multiset (Block F T U) // Block.total l = 3}

abbrev WData (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := Blocks F (RankTwo.WeilClass F) (RankThree.WeilClass F)

abbrev AData (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := Blocks F (RankTwo.AutoClass F) (RankThree.AutoClass F)

namespace Blocks

def map (c : ContinuousQuasiChar F → ContinuousQuasiChar F)
    (f : T → T') (g : U → U') (l : Blocks F T U) : Blocks F T' U' :=
  ⟨l.val.map (Block.map c f g), by rw [Block.total_map,l.property]⟩

def equiv (f : T ≃ T') (g : U ≃ U') : Blocks F T U ≃ Blocks F T' U' where
  toFun := map id f g
  invFun := map id f.symm g.symm
  left_inv l := by
    apply Subtype.ext
    change (l.val.map (Block.equiv f g)).map (Block.equiv f g).symm = l.val
    simp [Multiset.map_map]
  right_inv l := by
    apply Subtype.ext
    change (l.val.map (Block.equiv f g).symm).map (Block.equiv f g) = l.val
    simp [Multiset.map_map]

def single (u : U) : Blocks F T U :=
  ⟨{.three u}, by simp [Block.total,Block.dim]⟩

@[simp] theorem equiv_single (f : T ≃ T') (g : U ≃ U') (u : U) :
    equiv (F := F) f g (single u) = single (g u) := by
  apply Subtype.ext
  change Multiset.map (Block.map id f g) {Block.three u} = _
  rw [Multiset.map_singleton]
  rfl

end Blocks

def WBlock.twist (b : WBlock F) (ν : ContinuousQuasiChar F) : WBlock F :=
  b.map (· * ν) (·.twist ν) (·.twist ν)

def ABlock.twist (b : ABlock F) (ν : ContinuousQuasiChar F) : ABlock F :=
  b.map (· * ν) (·.twist ν) (·.twist ν)

def WData.twist (l : WData F) (ν : ContinuousQuasiChar F) : WData F :=
  l.map (· * ν) (·.twist ν) (·.twist ν)

def AData.twist (l : AData F) (ν : ContinuousQuasiChar F) : AData F :=
  l.map (· * ν) (·.twist ν) (·.twist ν)

theorem possible_sizes {a n : ℕ} (ha : 0 < a) (hn : 0 < n) (h : a*n ≤ 3) :
    n = 1 ∨ (a = 1 ∧ n = 2) ∨ (a = 1 ∧ n = 3) := by
  have hn' := (Nat.le_mul_of_pos_left n ha).trans h
  interval_cases n <;> omega

end
end GL3LLC.Full
