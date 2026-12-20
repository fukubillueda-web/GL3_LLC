import GL3LLC.WeilDeligneBlocks

/-!
# Monodromy and the block decomposition

The nilpotent operator vanishes exactly when it vanishes on every
summand. For a character block this is equivalent to length one.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace Parameter

variable {D A B : Parameter F}

theorem Isomorphic.N_zero_iff (h : D.Isomorphic A) : D.N = 0 ↔ A.N = 0 := by
  obtain ⟨e,_,he⟩ := h
  constructor
  · intro hD
    apply LinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [← he,hD,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  · intro hA
    apply LinearMap.ext
    intro v
    apply e.injective
    rw [he,hA,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem Split.N_zero_iff (h : D.Split A B) : D.N = 0 ↔ A.N = 0 ∧ B.N = 0 := by
  obtain ⟨e,_,he⟩ := h
  constructor
  · intro hD
    have hzero (a : A.rep) (b : B.rep) : (A.N a,B.N b) = (0,0) := by
      obtain ⟨u,hu⟩ := e.surjective (a,b)
      have h := he u
      rw [hu,hD,LinearMap.zero_apply,map_zero] at h
      exact h.symm
    exact ⟨LinearMap.ext fun a => congrArg Prod.fst (hzero a 0),
      LinearMap.ext fun b => congrArg Prod.snd (hzero 0 b)⟩
  · rintro ⟨hA,hB⟩
    apply LinearMap.ext
    intro v
    apply e.injective
    rw [he,hA,hB,LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
    rfl

end Parameter

theorem special_N_eq_zero_iff (χ : ContinuousQuasiChar F) (m : ℕ) :
    (special χ m).N = 0 ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    let j : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
    have hv := (special_N_zero_iff χ m (fun _ => 1)).mp (by rw [h]; rfl)
    exact one_ne_zero (hv j)
  · rintro rfl
    apply LinearMap.ext
    exact fun v => (special_N_zero_iff χ 0 v).mpr (fun j => Fin.elim0 j)

/-- Direct sums have zero monodromy if and only if all the blocks do. -/
theorem Decomposes.N_zero_iff {D : Parameter F} {l : Multiset (WBlock F)}
    (h : Decomposes D l) : D.N = 0 ↔ ∀ b ∈ l, b.parameter.N = 0 := by
  induction h with
  | one h => simpa using h.N_zero_iff
  | cons h ha _ ih => rw [h.N_zero_iff,ha.N_zero_iff,ih]; simp

namespace Decomposes

variable {D : Parameter F} {χ η ζ : ContinuousQuasiChar F}

theorem N_zero_three_lines
    (h : Decomposes D {Block.line χ 0, Block.line η 0, Block.line ζ 0}) : D.N = 0 := by
  rw [h.N_zero_iff]
  simp [WBlock.parameter]
  exact ⟨(special_N_eq_zero_iff χ 0).mpr rfl, (special_N_eq_zero_iff η 0).mpr rfl,
    (special_N_eq_zero_iff ζ 0).mpr rfl⟩

theorem N_ne_zero_special (h : Decomposes D {Block.line χ 2}) : D.N ≠ 0 := by
  intro he
  have hz := h.N_zero_iff.mp he (Block.line χ 2) (by simp)
  exact (by decide : 2 ≠ (0 : ℕ)) ((special_N_eq_zero_iff χ 2).mp hz)

theorem N_zero_two_line {r : RankTwo.WeilClass F}
    (h : Decomposes D {Block.two r, Block.line χ 0}) : D.N = 0 := by
  rw [h.N_zero_iff]
  simp [WBlock.parameter]
  exact ⟨rfl,(special_N_eq_zero_iff χ 0).mpr rfl⟩

theorem N_ne_zero_special_line
    (h : Decomposes D {Block.line χ 1, Block.line η 0}) : D.N ≠ 0 := by
  intro he
  have hz := h.N_zero_iff.mp he (Block.line χ 1) (by simp)
  exact one_ne_zero ((special_N_eq_zero_iff χ 1).mp hz)

end Decomposes

theorem blocks_special (χ : ContinuousQuasiChar F) :
    (blocks F ⟨(special χ 2).cls, special_dim χ 2⟩).val = {Block.line χ 2} :=
  (blocks_spec _ (special_dim χ 2) {Block.line χ 2}).mp (.one (.refl _))

variable (D : Parameter F) (hd : D.dim = 3)

theorem N_zero_of_blocks_three_lines (χ η ζ : ContinuousQuasiChar F)
    (h : (blocks F ⟨D.cls,hd⟩).val = {Block.line χ 0, Block.line η 0, Block.line ζ 0}) :
    D.N = 0 :=
  ((blocks_spec D hd _).mpr h).N_zero_three_lines

theorem N_ne_zero_of_blocks_special (χ : ContinuousQuasiChar F)
    (h : (blocks F ⟨D.cls,hd⟩).val = {Block.line χ 2}) : D.N ≠ 0 :=
  ((blocks_spec D hd _).mpr h).N_ne_zero_special

theorem N_zero_of_blocks_two_line (r : RankTwo.WeilClass F) (χ : ContinuousQuasiChar F)
    (h : (blocks F ⟨D.cls,hd⟩).val = {Block.two r, Block.line χ 0}) : D.N = 0 :=
  ((blocks_spec D hd _).mpr h).N_zero_two_line

theorem N_ne_zero_of_blocks_special_line (χ η : ContinuousQuasiChar F)
    (h : (blocks F ⟨D.cls,hd⟩).val = {Block.line χ 1, Block.line η 0}) : D.N ≠ 0 :=
  ((blocks_spec D hd _).mpr h).N_ne_zero_special_line

end GL3LLC.Full
