import GL3LLC.TameNormObstruction
import GL3LLC.LocalWeilWild
import GL3LLC.CubicInertiaDegree
import GL3LLC.TameHighCoefficient
import GL3LLC.BoundaryCompositum
import GL3LLC.NormalizedAdditiveExistence

/-!
# Inducing a positive-Swan line from a totally ramified tame field

Bushnell–Henniart, *The essentially tame local Langlands correspondence I*,
Introduction §3, p. 686 and Appendix A.2, pp. 707–708.
We use only irreducibility of induction from an admissible pair.
The intermediate-field tests, Swan calculation and restriction to
inertia are separate deductions.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.Fourier
open LocalWeil ArtinTraceCharacter MonomialInduction

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The two norm tests of BH05I, with intermediate fields expressed
as local field towers. The kernel test on principal units is sufficient
for the second test, since any factorization kills the norm kernel. -/
def Admissible (χ : ContinuousQuasiChar E) : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra F K] [Algebra K E] [IsScalarTower F K E]
    [ValuativeExtension F K] [ValuativeExtension K E]
    [Module.Finite F K] [Module.Finite K E] [Algebra.IsSeparable K E],
    ((∀ u : Eˣ, normUnits K E u = 1 → χ u = 1) → Module.finrank K E = 1) ∧
    ((∀ u ∈ unitFiltration E 1, normUnits K E u = 1 → χ u = 1) →
      ramificationIndex K E = 1)

/-- Bushnell–Henniart 2005 I, Appendix A.2, Proposition. -/
axiom bh_induction (χ : ContinuousQuasiChar E)
    (ht : ¬ residueCharacteristic F ∣ ramificationIndex F E) (ha : Admissible F E χ) :
    Irreducible F (induced F E χ)

omit [Algebra.IsSeparable F E] in
theorem total_intermediate (hres : residueDegree F E = 1)
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra F K] [Algebra K E] [IsScalarTower F K E]
    [ValuativeExtension F K] [ValuativeExtension K E]
    [Module.Finite F K] [Module.Finite K E] :
    residueDegree K E = 1 := by
  have h := Module.finrank_mul_finrank F K E
  rw [finrank_eq_ramificationIndex_mul_residueDegree F K,
    finrank_eq_ramificationIndex_mul_residueDegree K E,
    finrank_eq_ramificationIndex_mul_residueDegree F E,hres,mul_one,
    BoundaryCompositum.ramification_tower F K E] at h
  apply Nat.eq_one_of_dvd_one
  have hp := Nat.mul_pos (ramificationIndex_pos K E) (ramificationIndex_pos F K)
  have hmul : residueDegree F K * residueDegree K E = 1 := by
    apply Nat.mul_left_cancel hp
    rw [mul_one]
    refine Eq.trans ?_ h
    ac_rfl
  exact hmul ▸ Nat.dvd_mul_left _ _

/-- The degree is a unit and its trace multiple is invertible
on the residue field. -/
theorem tame_trace_conductor (ht : ¬ residueCharacteristic F ∣ Module.finrank F E)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    (traceAddCharData F E ψ).conductor = -1 := by
  apply (traceAddCharData F E ψ).isConductor.unique
  apply IsAdditiveConductor.of_boundary
  · rw [neg_neg]
    intro x hx
    rw [traceAddCharData_apply]
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    simpa using (TameHighNorm.norm_bounds F E _ rfl 0 x (by simpa using hx)).1
  rw [neg_neg, sub_self]
  intro hvan
  obtain ⟨y,hy,hne⟩ := ψ.isConductor.exists_ne_one_of_lt (r := 0) (by omega)
  let n := Module.finrank F E
  have hn : ord F (n : F) = 0 := by
    have hl : 0 ≤ ord F (n:F) :=
      (ord_nonneg_iff_mem_integer F _).mpr (show (n:F) ∈ ringOfIntegers F by simp)
    have hh : ¬ (n:F) ∈ lattice F 1 := by
      intro h
      have h' := (residueMap_eq_zero_iff F (n:ringOfIntegers F)).mpr h
      rw [map_natCast,CharP.cast_eq_zero_iff (ResidueField F) (residueCharacteristic F)] at h'
      exact ht h'
    rw [mem_lattice,not_le] at hh
    obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hh.trans_le le_top))
    rw [← hj] at hl hh ⊢
    norm_cast at hl hh ⊢
    omega
  have hn0 : (n:F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [hn])
  have hx : y / n ∈ lattice F 0 := by
    rw [div_mem_lattice_iff F _ _ 0 _ hn,add_zero]
    exact hy
  have hm : algebraMap F E (y/n) ∈ lattice E 0 := by
    rw [mem_lattice,ord_algebraMap]
    simpa using nsmul_le_nsmul_right ((mem_lattice F).mp hx) (ramificationIndex F E)
  have he := hvan _ hm
  rw [traceAddCharData_apply,Algebra.trace_algebraMap,nsmul_eq_mul,mul_div_cancel₀ _ hn0] at he
  exact hne he

/-- This also handles the rank-one tame parameter fields. -/
theorem induced_no_fixed (χ : ContinuousQuasiChar E)
    (hc : 0 < (canonicalLocalQuasiCharData E χ).conductor)
    (hi : Irreducible F (induced F E χ)) :
    inertiaFixed F (induced F E χ) = ⊥ := by
  refine (hi.1 _ (inertiaFixed_stable F _)).resolve_right ?_
  intro htop
  have ht : QuasiCharTrivialOnUnitFiltration E χ 0 := by
    intro u hu
    obtain ⟨g,rfl⟩ := (reciprocity E).1 u
    have hg := (mem_inertia_iff_recMap_mem_unitGroup E g).mpr
      (unitFiltration_le_unitGroup _ _ hu)
    have hI := small_inclusion F E ∅ g (by simpa using (mem_inertia E g).mp hg)
    let D := frame F E
    let b := D.basis (lift E χ)
    have hmem (v : induced F E χ) : v ∈ inertiaFixed F (induced F E χ) := by rw [htop]; exact Submodule.mem_top
    have he := (mem_inertiaFixed F _ _).mp (hmem (b D.x)) _ hI
    change (D.rep (lift E χ)).ρ (D.i g) (D.basis (lift E χ) D.x) = D.basis (lift E χ) D.x at he
    rw [Frame.rep_basis, D.cocycle_i_x, D.i_smul_x, lift_apply] at he
    exact Units.ext (smul_left_injective ℂ (b.ne_zero D.x) (he.trans (one_smul ℂ _).symm))
  exact (Nat.not_le.mpr hc) ((canonicalLocalQuasiCharData E χ).isConductor.minimal _ ht)


variable (hres : residueDegree F E = 1) (ht : ¬ residueCharacteristic F ∣ Module.finrank F E)
  (χ : ContinuousQuasiChar E) (m : ℕ) (hm : 0 < m)
  (hc : (canonicalLocalQuasiCharData E χ).conductor = m+1)
  (hcop : (Module.finrank F E).Coprime m)

include hres ht hm hc hcop

omit [Algebra.IsSeparable F E] in
theorem admissible_of_coprime : Admissible F E χ := by
  intro K _ _ _ _ _ _ _ _ _ _ _ _
  have hres' := total_intermediate F E hres K
  have hd : Module.finrank K E ∣ Module.finrank F E := by
    rw [← Module.finrank_mul_finrank F K E]
    exact Nat.dvd_mul_left _ _
  have ht' : ¬ residueCharacteristic E ∣ Module.finrank K E := by
    rw [residueCharacteristic_extension_eq F E]
    exact fun h => ht (h.trans hd)
  have he := norm_obstruction K E hres' ht' χ m hm hc (Nat.Coprime.of_dvd_left hd hcop)
  refine ⟨fun h => he (fun u _ => h u), fun h => ?_⟩
  simpa only [finrank_eq_ramificationIndex_mul_residueDegree K E, hres', mul_one] using he h

/-- First assertion of the tame induction lemma, including the exact
Artin exponent and the inertia restriction. -/
theorem tame_induction :
    smooth F (induced F E χ) ∧ Module.finrank ℂ (induced F E χ) = Module.finrank F E ∧
    Irreducible F (induced F E χ) ∧ irreducibleOnInertia F (induced F E χ) ∧
    artinConductor F (induced F E χ) = m + Module.finrank F E ∧
    swan F (induced F E χ) = m := by
  have heq := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hres,mul_one] at heq
  have hi := bh_induction F E χ (by rwa [← heq])
    (admissible_of_coprime F E hres ht χ m hm hc hcop)
  have hs := smooth_induced F E χ
  have hd := induced_finrank F E χ
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  have ha : artinConductor F (induced F E χ) = m + Module.finrank F E := by
    have h := artin_induced_of_residueDegree_one F E hres ψ (canonicalLocalQuasiCharData E χ)
    rw [hψ,tame_trace_conductor F E ht ψ hψ,hc,mul_neg_one] at h
    change (artinConductor F (induced F E χ):ℤ) + _ = _ at h
    omega
  have hw : swan F (induced F E χ) = m := by
    rw [swan, induced_no_fixed F E χ (by omega) hi, finrank_bot, Nat.sub_zero,ha,hd,
      Nat.add_sub_cancel]
  exact ⟨hs,hd,hi,irreducible_inertia F _ ψ hs hi (by rwa [hd,hw]),ha,hw⟩

end GL3LLC.Fourier
