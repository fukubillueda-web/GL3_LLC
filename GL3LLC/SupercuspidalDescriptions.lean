import GL3LLC.SupercuspidalAll

/-!
# Descriptions of the supercuspidal correspondence

The graph determines the images of the cubic constructions. In particular,
a comparison after any character twist determines the original class,
even when two comparisons use different additive characters.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.Correspondence

open CubicComparison CubicInductionConstant

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {e : AutoClass F ≃ WeilClass F}
  (he : Correspondence F e)

include he

theorem match_iff {ψ : LocalAddCharData F} (hψ : ψ.conductor = -1)
    (a : AutoClass F) (r : WeilClass F) : Match ψ a r ↔ e a = r :=
  (standardMatch_iff ψ hψ a r).symm.trans (he.1 ψ a r)

/-- Untwist the image of a twist, for an arbitrary nontrivial additive character. -/
theorem untwist_iff (ψ : LocalAddCharData F) (a : AutoClass F) (ν : ContinuousQuasiChar F)
    (r : WeilClass F) : StandardMatch ψ (a.twist ν) r ↔ e a = r.twist ν⁻¹ := by
  rw [he.1, he.2]
  constructor
  · rintro rfl
    exact (WeilClass.twist_cancel _ _).symm
  · intro h
    rw [h, WeilClass.twist_cancel_left]

theorem untwist_independent {ψ φ : LocalAddCharData F} {a : AutoClass F}
    {ν η : ContinuousQuasiChar F} {r t : WeilClass F}
    (h : StandardMatch ψ (a.twist ν) r) (k : StandardMatch φ (a.twist η) t) :
    r.twist ν⁻¹ = t.twist η⁻¹ :=
  ((he.untwist_iff ψ a ν r).mp h).symm.trans ((he.untwist_iff φ a η t).mp k)

/-- A cubic comparison with all its local factors gives the image of the
actual supercuspidal class, independently of its presentation. -/
theorem cubic {ψ : LocalAddCharData F} (hψ : ψ.conductor = -1) {m : ℕ}
    (C : CubicParameter F m) (ξ : ContinuousQuasiChar C.E) (A : Auto F) (R : Weil F)
    (h : Matches F C.E ψ m ξ A.rep R.rep) : e A.cls = R.cls := by
  let ω : ContinuousQuasiChar F := ⟨ξ.toMonoidHom.comp C.scalarUnits,
    ξ.continuous.comp (Units.continuous_map (LanglandsFirstMainLemma.continuous_algebraMap F C.E))⟩
  apply (he.match_iff hψ _ _).mp
  apply (match_cls hψ A R).mpr
  have hε := epsilon_all F ψ m ξ A.rep R.rep h
  obtain ⟨_, _, _, _, _, _, _, _, hd, hω, _⟩ := h
  exact ⟨ω, hd, hω, hε⟩

theorem cubic_untwist {ψ : LocalAddCharData F} (hψ : ψ.conductor = -1) {m : ℕ}
    (C : CubicParameter F m) (ξ : ContinuousQuasiChar C.E)
    (a : AutoClass F) (ν : ContinuousQuasiChar F) (A : Auto F) (hA : A.cls = a.twist ν)
    (R : Weil F) (h : Matches F C.E ψ m ξ A.rep R.rep) :
    e a = R.cls.twist ν⁻¹ := by
  rw [← he.cubic hψ C ξ A R h, hA, he.2, WeilClass.twist_cancel]

/-- Both the chosen twist and the cubic presentation may vary. -/
theorem cubic_independent {ψ φ : LocalAddCharData F}
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) {m n : ℕ}
    (C : CubicParameter F m) (D : CubicParameter F n)
    (ξ : ContinuousQuasiChar C.E) (ζ : ContinuousQuasiChar D.E)
    (a : AutoClass F) (ν η : ContinuousQuasiChar F)
    (A B : Auto F) (hA : A.cls = a.twist ν) (hB : B.cls = a.twist η)
    (R S : Weil F) (h : Matches F C.E ψ m ξ A.rep R.rep)
    (k : Matches F D.E φ n ζ B.rep S.rep) : R.cls.twist ν⁻¹ = S.cls.twist η⁻¹ :=
  (he.cubic_untwist hψ C ξ a ν A hA R h).symm.trans
    (he.cubic_untwist hφ D ζ a η B hB S k)

theorem essentially_tame (r : TameWeil F) : e (BH.correspondence F r).val = r.val := by
  obtain ⟨ψ, hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  exact (he.match_iff hψ _ _).mp (tame_matching ψ hψ r)

/-- Away from residue characteristic three, the graph is exactly the
inverse of the essentially tame correspondence on all classes. -/
theorem prime_to_three (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hp : residueCharacteristic F ≠ 3) :
    e.symm = (allWeilEquiv F hp).symm.trans
      ((BH.correspondence F).trans (allAutoEquiv F ψ hψ hp)) := by
  apply Equiv.ext
  intro r
  exact e.symm_apply_eq.mpr (he.essentially_tame ⟨r, r.tame hp⟩).symm

theorem rectified_pair (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hp : residueCharacteristic F ≠ 3) (P : Pair F) :
    ∃ μ : ContinuousQuasiChar P.E, μ ^ 4 = 1 ∧ (∀ u ∈ unitFiltration P.E 1, μ u = 1) ∧
      (∀ t : Fˣ, μ (Units.map (algebraMap F P.E).toMonoidHom t) = discriminantDet F P.E t) ∧
      ∃ h : Admissible F P.E (μ * P.ξ),
        e (pairAutoEquiv F ψ hψ hp (P.change (μ * P.ξ) h).cls) =
          pairWeilEquiv F hp P.cls := by
  obtain ⟨μ, hμ, hu, ht, h, hrect⟩ := P.rectifier
  refine ⟨μ, hμ, hu, ht, h, ?_⟩
  rw [pairAutoEquiv_cls, ← hrect]
  exact he.essentially_tame P.parameter

variable [CharP (ResidueField F) 3]

section Unramified

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
  [Module.Finite F L] [IsGalois F L] (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)

theorem unramified_cubic (ξ : Reg F L) :
    e (autoEquiv F L hdeg hres (orbit F L ξ)).val = (induction F L hdeg ξ).cls := by
  obtain ⟨ψ, hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  rw [← weilEquiv_orbit F L hdeg hres]
  exact (he.match_iff hψ _ _).mp (unramified_cubic_pairing F L hdeg hres ψ hψ ξ).1

theorem unramified_orbit (x : Orbit F L) :
    e (autoEquiv F L hdeg hres x).val = (weilEquiv F L hdeg hres x).val := by
  obtain ⟨ξ, rfl⟩ := orbit_surjective F L x
  rw [weilEquiv_orbit]
  exact he.unramified_cubic L hdeg hres ξ

end Unramified

omit [CharP (ResidueField F) 3] in
/-- Outside the unramified cubic family a positive prime-to-three Swan
twist suffices in either characteristic. -/
theorem lower (a : AutoClass F) (ha : a.number ≠ 3) :
    ∃ (ν : ContinuousQuasiChar F) (r : WeilClass F),
      0 < (a.twist ν).swan ∧ ¬ 3 ∣ (a.twist ν).swan ∧
      (∀ ψ : LocalAddCharData F, StandardMatch ψ (a.twist ν) r) ∧ e a = r.twist ν⁻¹ := by
  obtain ⟨ψ, hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨ν, hpos, hp⟩ := a.lower hψ ha
  refine ⟨ν, e (a.twist ν), hpos, hp, fun φ => (he.1 φ _ _).mpr rfl, ?_⟩
  rw [he.2, WeilClass.twist_cancel]

variable [CharZero F]

/-- The actual mixed-characteristic construction, retaining the adapted
cubic data and a representative of the corresponding Weil class. -/
theorem mixed_minimal (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hψ₀ : CubicResidueData.NormalizedPsi F ψ) (A : Auto F) (hp : ¬ 3 ∣ A.cls.swan) :
    ∃ (C : CubicParameter F A.cls.swan) (μ : LocalQuasiCharData C.E) (R : Weil F),
      C.IsAdapted ψ ∧ C.Model ψ A.rep μ.character ∧
      Matches F C.E ψ A.cls.swan μ.character A.rep R.rep ∧ e A.cls = R.cls := by
  obtain ⟨x, hx⟩ := exists_ord_eq F 1
  let π : ringOfIntegers F := ⟨x, (mem_lattice_zero_iff F).mp (by rw [mem_lattice, hx]; simp)⟩
  have hπ := (ord_eq_one_iff_isUniformizer F (π : F)).mp hx
  obtain ⟨C, μ, τ, had, hmodel, h⟩ := CubicParameter.mixed_matching ψ hψ hψ₀ hp A.rep π hπ
    A.superc (A.swan_cls ψ hψ).symm
  let R : Weil F := ⟨τ, h.1, h.2.1, h.2.2.1⟩
  exact ⟨C, μ, R, had, hmodel, h, he.cubic hψ C μ.character A R h⟩

theorem mixed_untwist (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hψ₀ : CubicResidueData.NormalizedPsi F ψ) (A : Auto F) (ha : A.cls.number ≠ 3) :
    ∃ (ν : ContinuousQuasiChar F) (C : CubicParameter F (A.twist ν).cls.swan)
      (μ : LocalQuasiCharData C.E) (R : Weil F),
      0 < (A.twist ν).cls.swan ∧ ¬ 3 ∣ (A.twist ν).cls.swan ∧
      C.IsAdapted ψ ∧ C.Model ψ (A.twist ν).rep μ.character ∧
      Matches F C.E ψ (A.twist ν).cls.swan μ.character (A.twist ν).rep R.rep ∧
      e A.cls = R.cls.twist ν⁻¹ := by
  obtain ⟨ν, hpos, hp⟩ := A.cls.lower hψ ha
  rw [← Auto.cls_twist] at hpos hp
  obtain ⟨C, μ, R, had, hmodel, h, _⟩ := he.mixed_minimal ψ hψ hψ₀ (A.twist ν) hp
  exact ⟨ν, C, μ, R, hpos, hp, had, hmodel, h,
    he.cubic_untwist hψ C μ.character A.cls ν (A.twist ν) (A.cls_twist ν) R h⟩

end GL3LLC.RankThree.Correspondence
