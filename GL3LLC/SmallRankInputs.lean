import GL3LLC.WeilDeligneBlocks

/-!
# Supercuspidal inputs for the full correspondence

Use the classical rank-two theorem only in rank two. In rank three take
the inverse of the unique graph from SupercuspidalAll. On characters
the labels on the two sides agree by local reciprocity.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open LocalWeil

noncomputable section

namespace RankTwo

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Standard Godement–Jacquet factors with self-dual measure. -/
axiom AutoClass.standardL (a : AutoClass F) (s : ℂ) : ℂ

axiom AutoClass.standardEpsilon (a : AutoClass F) (ψ : LocalAddCharData F) (s : ℂ) : ℂ

def Correspondence (e : WeilClass F ≃ AutoClass F) : Prop :=
  (∀ r, (e r).Scalar r.det) ∧
  (∀ r ν, e (r.twist ν) = (e r).twist ν) ∧
  (∀ r ψ s, (e r).standardEpsilon ψ s = r.eps ψ s) ∧
  ∀ r (Φ : W F) (s : ℂ), Full.degree F Φ = 1 → (e r).standardL s = r.standardL Φ s

variable (F)

/-- Bushnell–Henniart §42.1, restricted to rank-two supercuspidals.
For the rank-two statement see also Henniart (1983) §§2.10 and 3.16–3.18
and Ganapathy Theorem 7.1 for pairs of ranks (2,1). -/
axiom bushnell_henniart : ∃ e : WeilClass F ≃ AutoClass F, Correspondence e

def ll : WeilClass F ≃ AutoClass F := (bushnell_henniart F).choose

theorem ll_spec : Correspondence (ll F) := (bushnell_henniart F).choose_spec

variable {F}

theorem twisted_factors (r : WeilClass F) (ν : ContinuousQuasiChar F) (ψ : LocalAddCharData F)
    (Φ : W F) (hΦ : Full.degree F Φ = 1) (s : ℂ) :
    (ll F r).Scalar r.det ∧
    ((ll F r).twist ν).standardL s = (r.twist ν).standardL Φ s ∧
    ((ll F r).twist ν).standardEpsilon ψ s = (r.twist ν).eps ψ s := by
  have h := ll_spec F
  rw [← h.2.1]
  exact ⟨h.1 r,h.2.2.2 _ _ _ hΦ,h.2.2.1 _ _ _⟩

end RankTwo

namespace Full

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def ll₃ : RankThree.WeilClass F ≃ RankThree.AutoClass F :=
  (RankThree.supercuspidal F).exists.choose.symm

theorem ll₃_spec : RankThree.Correspondence F (ll₃ F).symm :=
  (RankThree.supercuspidal F).exists.choose_spec

def segmentMap : WBlock F ≃ ABlock F := Block.equiv (RankTwo.ll F) (ll₃ F)

def matchData : WData F ≃ AData F := Blocks.equiv (RankTwo.ll F) (ll₃ F)

variable {F}

theorem ll₃_twist (r : RankThree.WeilClass F) (ν : ContinuousQuasiChar F) :
    ll₃ F (r.twist ν) = (ll₃ F r).twist ν := by
  apply (ll₃ F).symm.injective
  rw [(ll₃_spec F).2,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem ll₃_match (r : RankThree.WeilClass F) (ψ : LocalAddCharData F) :
    RankThree.StandardMatch ψ (ll₃ F r) r :=
  ((ll₃_spec F).1 ψ _ _).mpr ((ll₃ F).symm_apply_apply r)

theorem ll₃_scalar (r : RankThree.WeilClass F) : (ll₃ F r).Scalar r.det := by
  obtain ⟨ψ,_⟩ := CubicResidueData.exists_conductor_neg_one F
  exact (ll₃_match r ψ).1

theorem ll₃_eps (r : RankThree.WeilClass F) (ψ : LocalAddCharData F) (s : ℂ) :
    (ll₃ F r).standardEpsilon ψ s = r.eps ψ s := by
  simpa only [RankThree.WeilClass.twist_one, RankThree.AutoClass.twist_one] using
    ((ll₃_match r ψ).2 1 s).symm

theorem segmentMap_twist (b : WBlock F) (ν : ContinuousQuasiChar F) :
    segmentMap F (b.twist ν) = (segmentMap F b).twist ν := by
  cases b with
  | line χ m => rfl
  | two r => exact congrArg Block.two ((RankTwo.ll_spec F).2.1 r ν)
  | three r => exact congrArg Block.three (ll₃_twist r ν)

theorem matchData_val (l : WData F) :
    (matchData F l).val = l.val.map (segmentMap F) := rfl

theorem matchData_twist (l : WData F) (ν : ContinuousQuasiChar F) :
    matchData F (l.twist ν) = (matchData F l).twist ν := by
  apply Subtype.ext
  change (l.val.map (fun b : WBlock F => b.twist ν)).map (segmentMap F) =
    (l.val.map (segmentMap F)).map (fun b : ABlock F => b.twist ν)
  rw [Multiset.map_map, Multiset.map_map]
  exact congrArg (fun f => l.val.map f) (funext fun b => segmentMap_twist b ν)

end Full
end
end GL3LLC
