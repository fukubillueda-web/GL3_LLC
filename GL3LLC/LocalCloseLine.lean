import GL3LLC.CloseRestriction
import GL3LLC.FourierNumerical

/-!
# Rank-one local constants under a pointed isomorphism of triples

The bijection of unit quotients and the additive window compare each
summand at denominator π^(a-1). No close-fields epsilon theorem enters.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity
noncomputable section

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} (C : Proximity F K n)

private def integral (u : unitFiltration F 0) : ringOfIntegers F :=
  ⟨u.val, (ord_nonneg_iff_mem_integer F _).mp ((mem_unitFiltration_zero F _).mp u.property).ge⟩

private theorem unitCriterion (u : ringOfIntegers F) : IsUnit u ↔ (u : F) ∉ lattice F 1 := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← residueMap_eq_zero_iff]

private theorem unitIntegral (u : unitFiltration F 0) : IsUnit (integral u) := by
  rw [unitCriterion, mem_lattice]
  change ¬ (1 : WithTop ℤ) ≤ ord F (u.val : F)
  rw [(mem_unitFiltration_zero F _).mp u.property]
  simp

private def Related (u : unitFiltration F 0) (v : unitFiltration K 0) : Prop :=
  C.iso (reduce F n (integral u)) = reduce K n (integral v)

private theorem related_exists (hn : 0 < n) (u : unitFiltration F 0) :
    ∃ v, C.Related u v := by
  obtain ⟨v,hv⟩ := reduce_surjective K n (C.iso (reduce F n (integral u)))
  have hi := (C.unit_iff hn hv.symm).mp (unitIntegral u)
  rw [unitCriterion, mem_lattice,not_le] at hi
  have hzero : ord K (v : K) = 0 := by
    have h := (ord_nonneg_iff_mem_integer K _).mpr v.property
    obtain ⟨i,he⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hi.trans_le le_top))
    rw [← he] at hi h ⊢
    simp only [WithTop.coe_nonneg,WithTop.coe_lt_coe] at hi h
    rw [show i = 0 by omega, WithTop.coe_zero]
  let y : Kˣ := Units.mk0 (v : K) ((ord_ne_top_iff K).mp (by simp [hzero]))
  exact ⟨⟨y,(mem_unitFiltration_zero K _).mpr hzero⟩,hv.symm⟩

private theorem related_iff {u u' : unitFiltration F 0} {v v' : unitFiltration K 0}
    (h : C.Related u v) (h' : C.Related u' v') {a b : ℕ} (ha : a ≤ n) (hb : b = a) :
    unitFiltrationQuotientMk F (Nat.zero_le a) u = unitFiltrationQuotientMk F (Nat.zero_le a) u' ↔
    unitFiltrationQuotientMk K (Nat.zero_le b) v = unitFiltrationQuotientMk K (Nat.zero_le b) v' := by
  subst b
  rw [unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth,
      unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth]
  apply C.lattice_iff (u := integral u - integral u') (v := integral v - integral v') _ ha
  rw [map_sub,map_sub,map_sub,h,h']

private def changeUnit (hn : 0 < n) (u : unitFiltration F 0) := (C.related_exists hn u).choose

private theorem changeUnit_spec (hn : 0 < n) (u : unitFiltration F 0) :
    C.Related u (C.changeUnit hn u) := (C.related_exists hn u).choose_spec

private def changeClasses (hn : 0 < n) {a b : ℕ} (ha : a ≤ n) (hb : b = a) :
    UnitFiltrationQuotient F 0 a (Nat.zero_le _) ≃ UnitFiltrationQuotient K 0 b (Nat.zero_le _) where
  toFun := unitFiltrationQuotientLift F (Nat.zero_le a)
    (fun u => unitFiltrationQuotientMk K (Nat.zero_le b) (C.changeUnit hn u))
    (fun u u' h => (C.related_iff (C.changeUnit_spec hn u) (C.changeUnit_spec hn u') ha hb).mp
      ((unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth F _ u u').mpr h))
  invFun := unitFiltrationQuotientLift K (Nat.zero_le b)
    (fun v => unitFiltrationQuotientMk F (Nat.zero_le a) (C.symm.changeUnit hn v))
    (fun v v' h => (C.symm.related_iff (C.symm.changeUnit_spec hn v) (C.symm.changeUnit_spec hn v')
      (hb.symm ▸ ha) hb.symm).mp
      ((unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth K _ v v').mpr h))
  left_inv := by
    intro x
    obtain ⟨u,rfl⟩ := unitFiltrationQuotientMk_surjective F _ x
    rw [unitFiltrationQuotientLift_mk,unitFiltrationQuotientLift_mk]
    exact (C.related_iff (C.iso.symm_apply_eq.mp (C.symm.changeUnit_spec hn (C.changeUnit hn u))).symm
      (C.changeUnit_spec hn u) ha hb).mpr rfl
  right_inv := by
    intro y
    obtain ⟨v,rfl⟩ := unitFiltrationQuotientMk_surjective K _ y
    rw [unitFiltrationQuotientLift_mk,unitFiltrationQuotientLift_mk]
    exact (C.related_iff (C.changeUnit_spec hn _) (C.iso.symm_apply_eq.mp
      (C.symm.changeUnit_spec hn v)).symm ha hb).mp rfl

open LocalWeil Fourier FiniteGaloisRepresentations

def divisor (t : Fˣ) (ht : ord F (t:F) = 1)
    (χ : LocalQuasiCharData F) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    AdmissibleGamma F χ ψ :=
  ⟨t ^ ((χ.conductor:ℤ)-1), by
    rw [Units.val_zpow_eq_zpow_val,ord_zpow,ht,hψ,← sub_eq_add_neg]
    generalize (χ.conductor:ℤ) - 1 = d
    cases d with
    | ofNat m => simp
    | negSucc m => rw [negSucc_zsmul]; simp [Int.negSucc_eq]⟩

private theorem shift_divisor (t : Fˣ) (ht : ord F (t:F) = 1)
    (χ : LocalQuasiCharData F) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hχ : χ.conductor ≤ n) (u : F) :
    u / ((divisor t ht χ ψ hψ).val : F) =
    (t:F) ^ (1-(n:ℤ)) * ((t:F)^(n-χ.conductor) * u) := by
  simp only [divisor, Units.val_zpow_eq_zpow_val, div_eq_mul_inv, ← zpow_neg]
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ t.ne_zero, mul_comm u]
  congr 2
  omega

theorem matched_gauss (hn : 0 < n)
    (χ : LocalQuasiCharData F) (η : LocalQuasiCharData K)
    (hχ : χ.conductor ≤ n) (ha : η.conductor = χ.conductor)
    (hm : C.Compatible χ.character η.character)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData K)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hp : C.CompatibleAdd ψ φ) :
    finiteGaussSum χ ψ (divisor C.leftUnit C.ord_leftUnit χ ψ hψ) =
      finiteGaussSum η φ (divisor C.rightUnit C.ord_rightUnit η φ hφ) := by
  letI := unitFiltrationQuotientFintype F (Nat.zero_le χ.conductor)
  letI := unitFiltrationQuotientFintype K (Nat.zero_le η.conductor)
  unfold finiteGaussSum
  apply Fintype.sum_equiv (C.changeClasses hn hχ ha)
  intro x
  obtain ⟨u,rfl⟩ := unitFiltrationQuotientMk_surjective F _ x
  let v := C.changeUnit hn u
  have h := C.changeUnit_spec hn u
  have hm' : χ.character u.val = η.character v.val :=
    hm u.val v.val ⟨0,integral u,integral v,unitIntegral u,unitIntegral v,
      by simp [integral],by simp [integral],h⟩
  have hadd := hp (C.left^(n-χ.conductor) * integral u)
    (C.right^(n-η.conductor) * integral v) (by
      rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,C.uniformizer,ha,h])
  change ψ.character ((C.leftUnit:F) ^ (1-(n:ℤ)) * ((C.leftUnit:F)^(n-χ.conductor) * (u.val:F))) =
    φ.character ((C.rightUnit:K) ^ (1-(n:ℤ)) * ((C.rightUnit:K)^(n-η.conductor) * (v.val:K))) at hadd
  simp only [changeClasses,Equiv.coe_fn_mk,unitFiltrationQuotientLift_mk,finiteGaussSummand_mk,
    finiteGaussSummandRepresentative,hm']
  rw [shift_divisor _ _ _ _ _ hχ,shift_divisor _ _ _ _ _ (ha.symm ▸ hχ),hadd]

/-- Deligne's comparison for a line, including the last allowed Swan
conductor. The finite sum uses only the pointed truncated ring. -/
theorem rank_one_epsilon (hn : 0 < n)
    (ν : ContinuousQuasiChar F) (μ : ContinuousQuasiChar K)
    (hν : (canonicalLocalQuasiCharData F ν).conductor ≤ n) (hm : C.Compatible ν μ)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData K)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hp : C.CompatibleAdd ψ φ) (s : ℂ) :
    epsilon F (lineRep (lift F ν)) ψ s = epsilon K (lineRep (lift K μ)) φ s := by
  let χ := canonicalLocalQuasiCharData F ν
  let η := canonicalLocalQuasiCharData K μ
  have ha : η.conductor = χ.conductor := C.compatible_conductor hn hν hm
  let γ := divisor C.leftUnit C.ord_leftUnit χ ψ hψ
  let δ := divisor C.rightUnit C.ord_rightUnit η φ hφ
  have hg : χ.character γ.val = η.character δ.val := by
    change ν (C.leftUnit ^ ((χ.conductor:ℤ)-1)) = μ (C.rightUnit ^ ((η.conductor:ℤ)-1))
    rw [map_zpow,map_zpow,ha,hm _ _ C.rel_uniformizer]
  change epsilon F (lineRep (lift F χ.character)) ψ s = epsilon K (lineRep (lift K η.character)) φ s
  rw [epsilon,epsilon,line_artin,line_artin,lineRep_finrank,lineRep_finrank,
    line_central F χ ψ γ,line_central K η φ δ,hψ,hφ,EpsilonPower.power,EpsilonPower.power,
    C.residueCard_eq hn,ha]
  congr 1
  by_cases h : χ.conductor = 0
  · rw [deltaFinite_conductor_zero F χ h,deltaFinite_conductor_zero K η (ha.trans h),hg]
  rw [rank_one_finite_formula F χ ψ γ (by omega),rank_one_finite_formula K η φ δ (by omega),
    C.matched_gauss hn χ η hν ha hm ψ φ hψ hφ hp,hg,C.residueCard_eq hn]
  simp only [ha,δ]

end
end GL3LLC.CloseFields.Proximity
