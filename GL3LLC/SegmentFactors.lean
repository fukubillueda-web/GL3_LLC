import GL3LLC.NormalizedSegments

/-!
# Matching of the individual segments

On the automorphic side use the standard factors of a supercuspidal,
and for character segments the generalized Steinberg formulas of
Jacquet. These expressions are later related to the actual quotient by
the classical factor theorem. They contain no Weil–Deligne data.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open LocalWeil

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def ABlock.standardL (π : Fˣ) (s : ℂ) : ABlock F → ℂ
  | .line χ m => characterL χ π (s + (m : ℂ)/2)
  | .two a => a.standardL s
  | .three a => a.standardL s

def ABlock.standardEpsilon (π : Fˣ) (ψ : LocalAddCharData F) (s : ℂ) : ABlock F → ℂ
  | .line χ m => segmentEps χ m π ψ s
  | .two a => a.standardEpsilon ψ s
  | .three a => a.standardEpsilon ψ s

theorem segmentMap_omega (b : WBlock F) :
    (segmentMap F b).omega = b.parameter.det := (segmentMap_scalar b).omega_eq

theorem segmentMap_standardL (b : WBlock F) (Φ : W F) (hΦ : degree F Φ = 1) (s : ℂ) :
    ABlock.standardL (recMap F Φ) s (segmentMap F b) = b.parameter.standardL Φ s := by
  cases b with
  | line χ m => exact (special_standardL χ m Φ hΦ s).symm
  | two r =>
    exact ((RankTwo.ll_spec F).2.2.2 r Φ s hΦ).trans (ofTwo_standardL r Φ s).symm
  | three r =>
    change (ll₃ F r).standardL s = (ofThree r).standardL Φ s
    rw [ofThree_standardL,RankThree.AutoClass.standardL_eq_one]
    simpa only [RankThree.WeilClass.twist_one] using (r.standardL_twist 1 Φ s).symm

theorem segmentMap_eps (b : WBlock F) (Φ : W F) (hΦ : degree F Φ = 1)
    (ψ : LocalAddCharData F) (s : ℂ) :
    ABlock.standardEpsilon (recMap F Φ) ψ s (segmentMap F b) =
      b.parameter.eps Φ ψ s := by
  cases b with
  | line χ m => exact (special_eps χ m Φ hΦ ψ s).symm
  | two r => exact ((RankTwo.ll_spec F).2.2.1 r ψ s).trans (ofTwo_eps r Φ ψ s).symm
  | three r => exact (ll₃_eps r ψ s).trans (ofThree_eps r Φ ψ s).symm

theorem matchData_omega (l : WData F) :
    ((matchData F l).val.map ABlock.omega).prod =
      (l.val.map (fun b : WBlock F => b.parameter.det)).prod := by
  rw [matchData_val,Multiset.map_map]
  exact congrArg (fun f => (l.val.map f).prod) (funext fun b => segmentMap_omega b)

theorem matchData_standardL (l : WData F) (Φ : W F) (hΦ : degree F Φ = 1) (s : ℂ) :
    ((matchData F l).val.map (ABlock.standardL (recMap F Φ) s)).prod =
      (l.val.map (fun b : WBlock F => b.parameter.standardL Φ s)).prod := by
  rw [matchData_val,Multiset.map_map]
  exact congrArg (fun f => (l.val.map f).prod) (funext fun b => segmentMap_standardL b Φ hΦ s)

theorem matchData_eps (l : WData F) (Φ : W F) (hΦ : degree F Φ = 1)
    (ψ : LocalAddCharData F) (s : ℂ) :
    ((matchData F l).val.map (ABlock.standardEpsilon (recMap F Φ) ψ s)).prod =
      (l.val.map (fun b : WBlock F => b.parameter.eps Φ ψ s)).prod := by
  rw [matchData_val,Multiset.map_map]
  exact congrArg (fun f => (l.val.map f).prod) (funext fun b => segmentMap_eps b Φ hΦ ψ s)

end
end GL3LLC.Full
