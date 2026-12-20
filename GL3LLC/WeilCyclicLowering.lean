import GL3LLC.CyclicWildConductor
import GL3LLC.CyclicLoweringLayer
import GL3LLC.TameLoweringLayer
import GL3LLC.LoweringGaloisConductor
import GL3LLC.WeilTameExtension
import GL3LLC.CyclicBreakDifferent

/-!
# Lowering a cubic Weil conductor through a cyclic restriction

The Artin conductor of every twist is calculated using the inducing
character. Thus the uniqueness of cancellation on a norm layer gives
Galois invariance directly. This proves the lowering step without any
assumption about breaks of the lowered representation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open MonomialInduction ArtinTraceCharacter BoundaryCharacterAction CategoryTheory

variable (F T M : Type) [Field F] [Field T] [Field M]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]
  [Algebra T M] [ValuativeExtension T M] [Module.Finite T M] [IsGalois T M]
  (hchar : residueCharacteristic F = 3)
  (ht : ¬ 3 ∣ Module.finrank F T)
  (hdeg : Module.finrank T M = 3) (hres : residueDegree T M = 1)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (R : FDRep ℂ (W F)) (hs : smooth F R) (hw : irreducibleOnWildInertia F R)
  (ξ : LocalQuasiCharData M)
  (i : restrict F T R ≅ induced T M ξ.character)
  (hwT : irreducibleOnWildInertia T (induced T M ξ.character))

local notation "φ" => traceAddCharData F T ψ
local notation "eT" => ramificationIndex F T
local notation "τ" => induced T M ξ.character

/-- Wild irreducibility is invariant under a Weil isomorphism. -/
theorem wild_iso (X Y : FDRep ℂ (W F)) (e : X ≅ Y)
    (hX : irreducibleOnWildInertia F X) : irreducibleOnWildInertia F Y := by
  let f := FDRep.isoToLinearEquiv e
  refine ⟨fun L hL => ?_, by rw [← f.finrank_eq]; exact hX.2⟩
  have hinv (g : inertia F) (hg : g ∈ wildInertia F) (x : X)
      (hx : x ∈ L.comap f.toLinearMap) : X.ρ g.val x ∈ L.comap f.toLinearMap := by
    change f (X.ρ g.val x) ∈ L
    have he : f (X.ρ g.val x) = Y.ρ g.val (f x) :=
      by
        rw [FDRep.Iso.conj_ρ e]
        change f (X.ρ g.val x) = f (X.ρ g.val (f.symm (f x)))
        rw [f.symm_apply_apply]
    rw [he]
    exact hL g hg (f x) hx
  rcases hX.1 _ hinv with h | h
  · left
    apply bot_unique
    intro v hv
    obtain ⟨x,rfl⟩ := f.surjective v
    have hx : x ∈ L.comap f.toLinearMap := hv
    rw [h, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · right
    apply top_unique
    intro v _
    obtain ⟨x,rfl⟩ := f.surjective v
    exact show x ∈ L.comap f.toLinearMap by rw [h]; exact Submodule.mem_top

include hdeg hres in
/-- The last lower ramification group is detected by any uniformizer. -/
theorem cyclic_lower_break [CharP (ResidueField T) 3] (π : ringOfIntegers M)
    (hπ : (ValuativeRel.valuation M).IsUniformizer (π:M)) (b : ℕ)
    (hdiff : ord M (Polynomial.aeval (π:M) (Polynomial.derivative (minpoly T (π:M)))) =
      ((2*(b:ℤ)+2:ℤ) : WithTop ℤ)) :
    PrimeCyclicExtension.IsLowerBreak T M b := by
  have hex (g : M ≃ₐ[T] M) (hg : g ≠ 1) :
      0 < b ∧ ord M (g (π:M) / (π:M) - 1) = ((b:ℤ) : WithTop ℤ) := by
    obtain ⟨k,hk,ho,hd⟩ := CyclicCubicDerivative.exists_break T M hdeg hres π hπ g hg
    rw [hdiff,WithTop.coe_eq_coe] at hd
    obtain rfl : k = b := by omega
    exact ⟨hk,ho⟩
  constructor
  · apply top_unique
    intro g _
    by_cases hg : g = 1
    · rw [hg]; exact one_mem _
    obtain ⟨hb,ho⟩ := hex g hg
    rw [lowerRamificationGroup, Subgroup.mem_iInf]
    intro x
    obtain ⟨a,ha⟩ :=
      exists_ringOfIntegers_sub_mem_maximalIdeal_of_residueDegree_eq_one T M hres x
    have hx : (x:M) - algebraMap T M (a:T) ∈ lattice M 1 :=
      (residueMap_eq_zero_iff M _).mp ((IsLocalRing.residue_eq_zero_iff _).mpr ha)
    have he := CyclicCubicVariation.difference T M hdeg hres π hπ g b hb ho hx
    rw [map_sub, g.commutes, sub_sub_sub_cancel_right, add_comm] at he
    exact he
  · apply bot_unique
    intro g hg
    change g = 1
    by_contra h
    rw [lowerRamificationGroup, Subgroup.mem_iInf] at hg
    have hm : g (π:M) - (π:M) ∈ lattice M ((b:ℤ)+1+1) := hg π
    have hx : g (π:M)/(π:M)-1 ∈ lattice M ((b:ℤ)+1) := by
      rw [div_sub_one hπ.ne_zero, div_mem_lattice_iff M _ _ 1 _ (ord_uniformizer M hπ)]
      rwa [add_comm (1:ℤ)]
    rw [mem_lattice, (hex g h).2, WithTop.coe_le_coe] at hx
    omega

include hchar ht hdeg hres hψ hs hw i hwT

/-- The break and conductor computation over the tame splitting field. -/
theorem cyclic_restriction_conductor :
    ∃ b : ℕ, 0 < b ∧ PrimeCyclicExtension.IsLowerBreak T M b ∧
      b < ξ.conductor-1 ∧ eT * swan F R = ξ.conductor-1 + 2*b := by
  have hcharT : residueCharacteristic T = 3 := by
    letI := (extensionResidueMap F T).toAlgebra
    exact (Algebra.ringChar_eq (ResidueField F) (ResidueField T)).symm.trans hchar
  letI : CharP (ResidueField T) 3 := by
    have h : ringChar (ResidueField T) = 3 := hcharT
    exact h ▸ inferInstanceAs (CharP (ResidueField T) (ringChar (ResidueField T)))
  obtain ⟨π,hπ,_⟩ := exists_uniformizer_and_algebra_adjoin_eq_top_of_residueDegree_eq_one T M hres
  obtain ⟨g,_,_,hg⟩ := exists_noninvariant_unit_of_wild_induced T M hdeg hres ξ.character hwT
  have hg' : g ≠ 1 := by rintro rfl; exact hg rfl
  obtain ⟨b,hb,_,hdiff⟩ := CyclicCubicDerivative.exists_break T M hdeg hres π hπ g hg'
  have hgt := break_lt_swan_of_wild_induced T M hdeg hres hcharT π hπ b hdiff ξ hwT
  refine ⟨b,hb,cyclic_lower_break T M hdeg hres π hπ b hdiff,hgt,?_⟩
  have hd : Module.finrank ℂ τ = 3 := (induced_finrank T M ξ.character).trans hdeg
  have hr : 1 < Module.finrank ℂ R := by rw [← finrank_restrict_iso F T R τ i,hd]; decide
  have hir : Irreducible T τ := ⟨fun L hL => hwT.1 _ fun g _ => hL g.val, hwT.2⟩
  have hφ := TameHighCoefficient.trace_conductor F T hchar ht ψ hψ
  have htr := CubicTraceImage.traceAddCharData_conductor T M hdeg hres (2*b) π hπ
    (by push_cast; exact hdiff) φ hφ
  have ha := artin_induced_of_residueDegree_one T M hres φ ξ
  rw [hdeg,htr,hφ] at ha
  rw [← swan_tame_restriction F T hchar ht ψ hψ R hs hw hr τ hwT i,
    swan_of_irreducible T τ hir (by rw [hd]; decide),hd]
  omega


set_option maxHeartbeats 1200000 in
/-- One strict lowering step. Cancellation is unique on the entire
last unit layer, so its Galois conjugates agree on that layer. -/
theorem cyclic_lower_swan (d : ℕ) (hd : swan F R = 3*d) :
    ∃ χ : ContinuousQuasiChar F, IsMultiplicativeConductor F χ (d+1) ∧
      swan F (twist R (lift F χ)) < swan F R := by
  obtain ⟨b,hb,hbr,hgt,hrel⟩ :=
    cyclic_restriction_conductor F T M hchar ht hdeg hres ψ hψ R hs hw ξ i hwT
  have hcard : Nat.card (M ≃ₐ[T] M) = 3 := (IsGalois.card_aut_eq_finrank T M).trans hdeg
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : PrimeCyclicExtension T M :=
    ⟨inferInstance, isCyclic_of_prime_card hcard, hdeg.symm ▸ Nat.prime_three⟩
  rw [hd, mul_left_comm eT 3] at hrel
  let d' := eT*d
  let r := 3*d'-2*b
  have hd' : b < d' := by unfold d'; omega
  have hd₀ : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [d',hz] at hd')
  have hξ : ξ.conductor = r+1 := by unfold r d'; omega
  obtain ⟨η,hη,hcan⟩ := CyclicLoweringLayer.cancel T M hdeg hres b hbr d' hd' ξ.character
    (hξ ▸ ξ.isConductor)
  let a (μ : ContinuousQuasiChar T) :=
    canonicalLocalQuasiCharData M (ξ.character * μ.compNorm)
  have hq : (a η).conductor ≤ r := (a η).isConductor.minimal _ hcan
  have hinv (g : T ≃ₐ[F] T) (u : Tˣ) (hu : u ∈ unitFiltration T d') :
      η (Units.map g.toMonoidHom u) = η u := by
    have he : (a (pull g η)).conductor = (a η).conductor := by
      have h₁ := twist_artin_induced T M hres φ ξ.character (pull g η)
      have h₂ := twist_artin_induced T M hres φ ξ.character η
      rw [twist_artin_pull F T ψ R hs τ i g η] at h₁
      unfold a
      omega
    have hcan' : QuasiCharTrivialOnUnitFiltration M (ξ.character * (pull g η).compNorm) r :=
      ((a (pull g η)).trivialOnUnitFiltration_iff r).mpr (he ▸ hq)
    exact CyclicLoweringLayer.unique T M hdeg hres b hbr d' hd' ξ.character
      (pull g η) η hcan' hcan u hu
  obtain ⟨χ,hχ,hc⟩ := TameLoweringLayer.descend F T hchar ht d hd₀ η hη hinv
  refine ⟨χ,hχ,?_⟩
  let μ : ContinuousQuasiChar T := χ.compNorm
  have hcan' := CyclicLoweringLayer.transfer T M hdeg hres b hbr d' hd' ξ.character η μ
    hcan (fun u hu => (hc u hu).symm)
  have hlt : (a μ).conductor < ξ.conductor :=
    hξ.symm ▸ Nat.lt_succ_of_le ((a μ).isConductor.minimal _ hcan')
  have hdiff : artinConductor T (twist τ (lift T μ)) < artinConductor T τ := by
    have h₁ := twist_artin_induced T M hres φ ξ.character μ
    have h₂ := artin_induced_of_residueDegree_one T M hres φ ξ
    unfold a at hlt
    omega
  have hdim : Module.finrank ℂ τ = 3 := (induced_finrank T M ξ.character).trans hdeg
  have hr : 1 < Module.finrank ℂ R := by rw [← finrank_restrict_iso F T R τ i,hdim]; decide
  have hir : Irreducible T τ := ⟨fun L hL => hwT.1 _ fun g _ => hL g.val, hwT.2⟩
  have hir' := CubicWeil.irreducible_twist T τ (lift T μ) hir
  obtain ⟨j⟩ := restrict_twist_iso F T R τ i χ
  apply Nat.lt_of_mul_lt_mul_left (a := eT)
  rw [← swan_tame_restriction F T hchar ht ψ hψ _ (smooth_twist F R χ hs)
      (irreducible_wild_twist F R hw _) hr _ (irreducible_wild_twist T τ hwT (lift T μ)) j,
    ← swan_tame_restriction F T hchar ht ψ hψ R hs hw hr τ hwT i]
  have hpos : 0 < swan T τ := by
    rw [swan_tame_restriction F T hchar ht ψ hψ R hs hw hr τ hwT i, hd]
    exact Nat.mul_pos (ramificationIndex_pos F T) (by omega)
  rw [swan_of_irreducible T _ hir' (by rw [finrank_twist,hdim]; decide),finrank_twist]
  rw [swan_of_irreducible T _ hir (by rw [hdim]; decide)] at hpos ⊢
  omega


set_option maxHeartbeats 1200000 in
/-- Among all base twists take one of least Swan conductor. It cannot
have Swan divisible by three, including Swan zero. -/
theorem cyclic_lowering :
    ∃ χ : ContinuousQuasiChar F, 0 < swan F (twist R (lift F χ)) ∧
      ¬ 3 ∣ swan F (twist R (lift F χ)) := by
  classical
  let P (n : ℕ) := ∃ χ : ContinuousQuasiChar F, swan F (twist R (lift F χ)) = n
  have ex : ∃ n, P n := ⟨_,1,rfl⟩
  obtain ⟨χ,hχ⟩ := Nat.find_spec ex
  have hmin (ν : ContinuousQuasiChar F) :
      swan F (twist R (lift F χ)) ≤ swan F (twist R (lift F ν)) :=
    hχ.le.trans (Nat.find_min' ex ⟨ν,rfl⟩)
  suffices hp : ¬ 3 ∣ swan F (twist R (lift F χ)) from ⟨χ, by omega, hp⟩
  rintro ⟨d,hd⟩
  let μ : ContinuousQuasiChar T := χ.compNorm
  let ζ := canonicalLocalQuasiCharData M (ξ.character * μ.compNorm)
  obtain ⟨j⟩ := restrict_twist_iso F T R τ i χ
  obtain ⟨k⟩ := twist_induced T M ξ.character μ
  have hw' := wild_iso T _ _ k (irreducible_wild_twist T τ hwT _)
  obtain ⟨ν,_,hν⟩ := cyclic_lower_swan F T M hchar ht hdeg hres ψ hψ _
    (smooth_twist F R χ hs) (irreducible_wild_twist F R hw _) ζ (j ≪≫ k) hw' d hd
  rw [twist_twist, ← lift_mul] at hν
  exact not_lt.mpr (hmin _) hν

end GL3LLC.LocalWeil
