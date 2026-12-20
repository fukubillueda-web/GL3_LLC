import GL3LLC.FourierFiniteLine
import GL3LLC.WeilNormalizingTwist

/-!
# Unramified normalization of induced lines

The base twist normalizes the value at an extension uniformizer by using a
root of order the residue degree. The resulting character factors on units
through its conductor quotient. Finiteness then passes to the induction in
the monomial basis.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction

noncomputable section

/-- A monomial action has finite image if the stabilizer character does.
Each basis vector has only finitely many possible images. -/
theorem finite_frame {G H X : Type} [Group G] [Group H] [Fintype X] [MulAction G X]
    (D : Frame G H X) (χ : H →* ℂˣ) (hf : Set.Finite (Set.range χ)) :
    Set.Finite (Set.range (D.rep χ).ρ) := by
  classical
  letI : Finite (Set.range χ) := hf
  let b := D.basis χ
  let f : (X → X × Set.range χ) → Module.End ℂ (D.rep χ) :=
    fun p => b.constr ℂ fun x => ((p x).2.val : ℂ) • b (p x).1
  apply (Set.finite_range f).subset
  rintro _ ⟨g, rfl⟩
  refine ⟨fun x => (g • x, ⟨χ (D.cocycle g x), Set.mem_range_self _⟩), ?_⟩
  apply b.ext
  intro x
  rw [D.rep_basis]
  exact b.constr_basis ℂ _ x

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A character taking value one at a uniformizer has finite image, since
its values on integral units factor through the finite conductor quotient. -/
theorem finite_of_uniformizer (χ : ContinuousQuasiChar F) (π : Fˣ)
    (hπ : ord F (π : F) = 1) (hχ : χ π = 1) : Set.Finite (Set.range χ) := by
  let ν := canonicalLocalQuasiCharData F χ
  let f : unitFiltration F 0 → ℂˣ := fun u => χ u.val
  have hf (u v : unitFiltration F 0)
      (h : CongruentAtDepth (ν.conductor : ℤ) (u.val : F) (v.val : F)) : f u = f v := by
    have he := ν.isConductor.trivial _ ((div_mem_unitFiltration_iff_congruentAtDepth F _
      u.val v.val (unitFiltration_le_unitGroup F 0 u.property)
      (unitFiltration_le_unitGroup F 0 v.property)).mpr h)
    rw [map_div, div_eq_one] at he
    exact he
  apply (Set.finite_range (unitFiltrationQuotientLift F (Nat.zero_le ν.conductor) f hf)).subset
  rintro _ ⟨x, rfl⟩
  let n := unitOrder F x
  have ho : ord F ((π : F) ^ n) = (n : WithTop ℤ) := by
    rw [ord_zpow, hπ]
    cases n with
    | ofNat d => simp
    | negSucc d => rw [negSucc_zsmul]; simp [Int.negSucc_eq]
  have hu : x / π ^ n ∈ unitFiltration F 0 := by
    rw [unitFiltration_zero, mem_unitGroup_iff_ord_eq_zero, Units.val_div_eq_div_val,
      Units.val_zpow_eq_zpow_val, ord_div, ho, ord_coe_eq_unitOrder,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub, show unitOrder F x - n = 0 from sub_self _,
      WithTop.coe_zero]
  refine ⟨unitFiltrationQuotientMk F _ ⟨_, hu⟩, ?_⟩
  rw [unitFiltrationQuotientLift_mk]
  change χ (x / π ^ n) = χ x
  rw [map_div, map_zpow, hχ, one_zpow, div_one]

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [Algebra.IsSeparable F E]

theorem finite_induced (χ : ContinuousQuasiChar E) (hf : Set.Finite (Set.range χ)) :
    Set.Finite (Set.range (induced F E χ).ρ) := by
  apply finite_frame (frame F E) (lift E χ)
  apply hf.subset
  rintro _ ⟨g, rfl⟩
  exact ⟨recMap E g, rfl⟩

/-- The norm of an extension uniformizer has order the residue degree.
Choosing a root of that degree normalizes the inducing line by a base twist. -/
theorem finite_norm_twist (χ : ContinuousQuasiChar E) :
    ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧
      Set.Finite (Set.range (χ * (ν.compNorm : ContinuousQuasiChar E) : ContinuousQuasiChar E)) := by
  obtain ⟨x, hx⟩ := exists_ord_eq F 1
  obtain ⟨y, hy⟩ := exists_ord_eq E 1
  let π := Units.mk0 x ((ord_ne_top_iff F).mp (by rw [hx]; simp))
  let ϖ := Units.mk0 y ((ord_ne_top_iff E).mp (by rw [hy]; simp))
  have hπ : ord F (π : F) = 1 := hx
  have hϖ : ord E (ϖ : E) = 1 := hy
  have hd := residueDegree_pos F E
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((χ ϖ)⁻¹ : ℂˣ).val hd
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, zero_pow hd.ne'] at hz
    exact ((χ ϖ)⁻¹).ne_zero hz.symm
  obtain ⟨ν, hu, hν⟩ := exists_unramified_value F π hπ (Units.mk0 z hz₀)
  have hm : normUnits F E ϖ / π ^ residueDegree F E ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      ord_div, coe_normUnits, ord_norm, hϖ, ord_pow, hπ, ← WithTop.coe_one,
      ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero]
  have hv := hu _ hm
  rw [map_div, div_eq_one, map_pow, hν] at hv
  refine ⟨ν, hu, finite_of_uniformizer E _ ϖ hϖ ?_⟩
  change χ ϖ * ν (normUnits F E ϖ) = 1
  rw [hv, show Units.mk0 z hz₀ ^ residueDegree F E = (χ ϖ)⁻¹ from
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0]; exact hz), mul_inv_cancel]

/-- An induced Weil representation has finite image after a single
unramified twist over the base, without an irreducibility hypothesis. -/
theorem finite_twist_induced (χ : ContinuousQuasiChar E) :
    ∃ μ : W F →* ℂˣ, unramified F μ ∧
      Set.Finite (Set.range (twist (induced F E χ) μ).ρ) := by
  obtain ⟨ν, hu, hf⟩ := finite_norm_twist F E χ
  obtain ⟨i⟩ := twist_induced F E χ ν
  exact ⟨lift F ν, fun g hg => hu _ (recMap_mem_unitGroup_of_mem_inertia F g hg),
    finite_iso F _ _ i.symm (finite_induced F E _ hf)⟩

end

end GL3LLC.Fourier
