import GL3LLC.ClassicalLanglandsQuotients

/-!
# The full GL₃ correspondence

The assignment takes a Weil–Deligne class to its collection of blocks,
changes only the supercuspidal labels and forms the normalized Langlands
quotient. No additive character occurs in the assignment. Its uniqueness
is with respect to this prescription, including at nongeneric classes.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open LocalWeil

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Equation `eq:full-WD-assignment`. -/
def LL : WD₃ F ≃ IrrClass F := (blocks F).trans ((matchData F).trans (J F))

/-- Every decomposition and every ordering of its matched segments by
decreasing exponent must give the indicated class as quotient. -/
def Prescribed (f : WD₃ F → IrrClass F) : Prop :=
  ∀ (D : Parameter F) (hd : D.dim = 3) (b : Multiset (WBlock F)), Decomposes D b →
    ∀ (π : Fˣ), ord F (π : F) = 1 → ∀ (l : List (ABlock F)),
      (l : Multiset (ABlock F)) = b.map (segmentMap F) → Ordered π l →
        QuotientOf l (f ⟨D.cls,hd⟩)

variable {F}

theorem prescribed_iff (f : WD₃ F → IrrClass F) :
    Prescribed F f ↔ f = ⇑(LL F) := by
  constructor
  · intro h
    funext d
    obtain ⟨π,hπ⟩ := exists_uniformizer F
    obtain ⟨d,hd⟩ := d
    obtain ⟨D,rfl⟩ := Quotient.mk_surjective d
    let b := blocks F ⟨D.cls,hd⟩
    obtain ⟨l,hl,ho⟩ := exists_ordered π (matchData F b).val
    exact ((quotient_iff π hπ (matchData F b) l hl ho _).mp
      (h D hd b.val ((blocks_spec D hd _).mpr rfl) π hπ l hl ho)).symm
  · rintro rfl D hd b hb π hπ l hl ho
    have h := (blocks_spec D hd b).mp hb
    rw [← h] at hl
    exact (quotient_iff π hπ (matchData F (blocks F ⟨D.cls,hd⟩)) l hl ho _).mpr rfl

theorem LL_prescribed (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Prescribed F (LL F) :=
  (prescribed_iff _).mpr rfl

theorem LL_admissible (d : WD₃ F) : (LL F d).Admissible :=
  (LL F d).admissible

/-- Agreement with the unique supercuspidal graph. -/
theorem LL_irreducible (r : RankThree.WeilClass F) :
    LL F (irreducible r) = ofSuper (ll₃ F r) := by
  change J F (matchData F (blocks F (irreducible r))) = _
  rw [blocks_irreducible,matchData,Blocks.equiv_single,J_single]

theorem LL_supercuspidal_iff (r : RankThree.WeilClass F) (a : RankThree.AutoClass F)
    (ψ : LocalAddCharData F) :
    LL F (irreducible r) = ofSuper a ↔ RankThree.StandardMatch ψ a r := by
  rw [LL_irreducible,ofSuper.injective.eq_iff,(ll₃_spec F).1]
  exact (ll₃ F).eq_symm_apply.symm.trans eq_comm

theorem LL_scalar (d : WD₃ F) : (LL F d).Scalar d.val.det := by
  rw [blocks_det,← matchData_omega]
  exact J_scalar _

theorem LL_twist (d : WD₃ F) (ν : ContinuousQuasiChar F) :
    LL F (d.twist ν) = (LL F d).twist ν := by
  change J F (matchData F (blocks F (d.twist ν))) = _
  rw [blocks_twist,matchData_twist,J_twist]
  rfl

theorem LL_factors (d : WD₃ F) (Φ : W F) (hΦ : degree F Φ = 1)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (LL F d).standardL s = d.val.standardL Φ s ∧
    (LL F d).standardEpsilon ψ s = d.val.eps Φ ψ s := by
  have hπ : ord F (recMap F Φ : F) = 1 := by
    rw [ord_coe_eq_unitOrder, show unitOrder F (recMap F Φ) = 1 from hΦ]
    rfl
  obtain ⟨hL,hE⟩ := J_factors (matchData F (blocks F d)) (recMap F Φ) hπ ψ s
  rw [matchData_standardL _ Φ hΦ, ← blocks_standardL] at hL
  rw [matchData_eps _ Φ hΦ, ← blocks_eps] at hE
  exact ⟨hL,hE⟩

theorem LL_twisted_factors (d : WD₃ F) (ν : ContinuousQuasiChar F) (Φ : W F)
    (hΦ : degree F Φ = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    ((LL F d).twist ν).standardL s = (d.twist ν).val.standardL Φ s ∧
    ((LL F d).twist ν).standardEpsilon ψ s = (d.twist ν).val.eps Φ ψ s := by
  rw [← LL_twist]
  exact LL_factors _ Φ hΦ ψ s

theorem LL_cuspidal_iff (d : WD₃ F) :
    (LL F d).Cuspidal ↔ blocks F d ∈ Set.range Blocks.single := by
  rw [← mem_range_ofSuper_iff]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨r,rfl⟩ := (ll₃ F).surjective a
    have hd := (LL F).injective ((LL_irreducible r).trans ha)
    exact ⟨r,(blocks_irreducible r).symm.trans (congrArg (blocks F) hd)⟩
  · rintro ⟨r,hr⟩
    have hd := (blocks F).injective ((blocks_irreducible r).trans hr)
    exact ⟨ll₃ F r,(LL_irreducible r).symm.trans (congrArg (LL F) hd)⟩

theorem LL_nonsupercuspidal (d : WD₃ F) :
    ¬ (LL F d).Cuspidal ↔
    (∃ t χ, (blocks F d).val = {Block.two t, Block.line χ 0}) ∨
    (∃ χ η ζ, (blocks F d).val = {Block.line χ 0, Block.line η 0, Block.line ζ 0}) ∨
    (∃ χ, (blocks F d).val = {Block.line χ 2}) ∨
    (∃ χ η, (blocks F d).val = {Block.line χ 1, Block.line η 0}) := by
  rw [LL_cuspidal_iff]
  exact Blocks.not_mem_range_single_iff _

/-- Theorem `thm:full-GL3-correspondence` for arbitrary nonarchimedean
local fields. Uniqueness already follows from the quotient prescription. -/
theorem full_GL3_correspondence (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃! f : WD₃ F ≃ IrrClass F,
      Prescribed F f ∧
      (∀ d, (f d).Admissible ∧ (f d).Scalar d.val.det) ∧
      (∀ r a ψ, f (irreducible r) = ofSuper a ↔ RankThree.StandardMatch ψ a r) ∧
      (∀ d ν, f (d.twist ν) = (f d).twist ν) ∧
      ∀ (d : WD₃ F) (ν : ContinuousQuasiChar F) (Φ : W F), degree F Φ = 1 →
        ∀ (ψ : LocalAddCharData F) (s : ℂ),
        ((f d).twist ν).standardL s = (d.twist ν).val.standardL Φ s ∧
        ((f d).twist ν).standardEpsilon ψ s = (d.twist ν).val.eps Φ ψ s := by
  refine ⟨LL F, ⟨LL_prescribed F,fun d => ⟨LL_admissible d,LL_scalar d⟩,
    LL_supercuspidal_iff,LL_twist,LL_twisted_factors⟩,?_⟩
  intro f hf
  exact Equiv.ext (congrFun ((prescribed_iff f).mp hf.1))

end
end GL3LLC.Full
