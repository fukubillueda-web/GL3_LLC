import GL3LLC.CyclicWeilQuotient
import GL3LLC.LocalWeilWild
import LanglandsFirstMainLemma.Delta.Elementary

/-!
# A conductor bound from wild irreducibility

A character of Swan conductor at most the lower break is invariant on
units under the Galois action. On the induced representation this makes
the inertia elements in the projection kernel act by scalars. The cyclic
projection then gives an inertia-stable eigenline.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open FiniteGaloisRepresentations MonomialInduction CubicNormalOverfield
open scoped Classical CubicNormalOverfield

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]

open Filter Topology in
private theorem exists_valuation_character (z : ℂˣ) :
    ∃ χ : ContinuousQuasiChar T, ∀ u : Tˣ, χ u = z ^ unitOrder T u := by
  let χ : Tˣ →* ℂˣ :=
    { toFun := fun u => z ^ unitOrder T u
      map_one' := by
        have ho : unitOrder T 1 = 0 := by
          apply WithTop.coe_injective (α := ℤ)
          rw [← ord_coe_eq_unitOrder, Units.val_one, ord_one, WithTop.coe_zero]
        rw [ho, zpow_zero]
      map_mul' := by
        intro u v
        have ho : unitOrder T (u*v) = unitOrder T u + unitOrder T v := by
          apply WithTop.coe_injective (α := ℤ)
          rw [WithTop.coe_add, ← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder,
            ← ord_coe_eq_unitOrder, Units.val_mul, ord_mul]
        rw [ho, zpow_add] }
  refine ⟨⟨χ, ?_⟩, fun u => rfl⟩
  apply continuous_of_continuousAt_one χ
  change Tendsto χ (𝓝 (1 : Tˣ)) (𝓝 (χ 1))
  rw [map_one, tendsto_def]
  intro s hs
  apply (unitFiltration_hasBasis_nhds_one T).mem_iff.mpr
  refine ⟨0, trivial, ?_⟩
  intro u hu
  have ho : unitOrder T u = 0 := by
    apply WithTop.coe_injective (α := ℤ)
    rw [← ord_coe_eq_unitOrder, WithTop.coe_zero]
    exact (mem_unitGroup_iff_ord_eq_zero T u).mp (unitFiltration_le_unitGroup T 1 hu)
  change z ^ unitOrder T u ∈ s
  rw [ho, zpow_zero]
  exact mem_of_mem_nhds hs

/-- Reciprocity sends inertia to units. The image of a smooth character on
inertia is finite, which forces the valuation of each image to be zero. -/
theorem recMap_mem_unitGroup_of_mem_inertia (g : W T) (hg : g ∈ inertia T) :
    recMap T g ∈ unitGroup T := by
  let z := Units.mk0 ((2:ℝ):ℂ) (by norm_num)
  obtain ⟨χ,hχ⟩ := exists_valuation_character T z
  let V := lineRep (lift T χ)
  have hs : smooth T V := by
    obtain ⟨S,hS⟩ := smooth_lift T χ
    refine ⟨S, fun t ht => LinearMap.ext fun v => ?_⟩
    change (lift T χ t : ℂ) • v = v
    rw [hS t ht, Units.val_one, one_smul]
  let J := V.ρ '' (inertia T : Set (W T))
  letI : Finite J := (finite_inertia_image T V hs).to_subtype
  let f (n : ℕ) : J := ⟨V.ρ (g ^ n), g ^ n, (inertia T).pow_mem hg n, rfl⟩
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h := congrArg (fun u : J => u.val (1:ℂ)) he
  change (lift T χ (g ^ m) : ℂ) * 1 = (lift T χ (g ^ n) : ℂ) * 1 at h
  rw [mul_one, mul_one, map_pow, map_pow, lift_apply, hχ, ← zpow_natCast,
    ← zpow_natCast, ← zpow_mul, ← zpow_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val] at h
  have h' : unitOrder T (recMap T g) * m = unitOrder T (recMap T g) * n := by
    apply (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zpow, Complex.ofReal_zpow]
    exact h
  rw [mem_unitGroup_iff_ord_eq_zero, ord_coe_eq_unitOrder, WithTop.coe_eq_zero]
  exact by_contra fun hn => hmn (Int.ofNat_injective (mul_left_cancel₀ hn h'))

/-- When all conjugates have the same character value, the inducing
subgroup element acts by that scalar on the entire coset basis. -/
private theorem scalar_of_conjugate_fixed {G H X : Type} [Group G] [Group H]
    [Fintype X] [MulAction G X] (D : Frame G H X) (χ : H →* ℂˣ)
    (h : H) (hinv : ∀ t : G, ∃ k, D.i k = t * D.i h * t⁻¹ ∧ χ k = χ h) :
    (D.rep χ).ρ (D.i h) = (χ h : ℂ) • (1 : Module.End ℂ (D.rep χ)) := by
  apply (D.basis χ).ext
  intro y
  obtain ⟨k,hk,hχ⟩ := hinv (D.s y)⁻¹
  rw [inv_inv] at hk
  have hy : D.i h • y = y := by
    calc
      D.i h • y = (D.i h * D.s y) • D.x := by rw [mul_smul, D.hs]
      _ = (D.s y * D.i k) • D.x := by rw [hk, ← mul_assoc, mul_inv_cancel_left]
      _ = y := by rw [mul_smul, D.i_smul_x, D.hs]
  have hc : D.cocycle (D.i h) y = k := by
    apply D.inj
    rw [D.i_cocycle, hy, hk]
  rw [D.rep_basis, hy, hc, hχ, LinearMap.smul_apply, Module.End.one_apply]

/-- If a map to a group of order three has scalar kernel on inertia,
then an eigenline of a lift of the image generator is stable on inertia. -/
private theorem not_wild_of_scalar_kernel {G : Type} [Group G]
    (p : W T →* G) (hp : Nat.card G = 3)
    (V : FDRep ℂ (W T)) (hr : 1 < Module.finrank ℂ V)
    (hker : ∀ x ∈ inertia T, p x = 1 → ∃ a : ℂ, V.ρ x = a • (1 : Module.End ℂ V)) :
    ¬ irreducibleOnWildInertia T V := by
  intro hw
  obtain ⟨t,ht,hgen⟩ : ∃ t ∈ inertia T, ∀ g ∈ inertia T, ∃ n : ℕ, p t ^ n = p g := by
    by_cases h : ∃ t ∈ inertia T, p t ≠ 1
    · obtain ⟨t,ht,ht'⟩ := h
      refine ⟨t,ht,fun g _ => ?_⟩
      exact (Submonoid.mem_powers_iff _ _).mp (mem_powers_of_prime_card hp ht')
    · push Not at h
      exact ⟨1, (inertia T).one_mem, fun g hg => ⟨0, by rw [pow_zero, h g hg]⟩⟩
  letI : Nontrivial V := Module.finrank_pos_iff.mp hw.2
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (V.ρ t)
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have hstable : ∀ g ∈ inertia T, ∀ w ∈ ℂ ∙ v, V.ρ g w ∈ ℂ ∙ v := by
    intro g hg w hw
    obtain ⟨n,hn⟩ := hgen g hg
    obtain ⟨c,hc⟩ := hker (g / t^n) ((inertia T).div_mem hg ((inertia T).pow_mem ht n))
      (by rw [map_div, map_pow, hn, div_self'])
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, ← div_mul_cancel g (t^n), map_mul, Module.End.mul_apply, hc,
      LinearMap.smul_apply, Module.End.one_apply, map_pow, hv.pow_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
  rcases hw.1 _ (fun g _ => hstable _ g.property) with hz | hall
  · exact hv.2 (Submodule.span_singleton_eq_bot.mp hz)
  have hdim : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton hv.2
  rw [hall, finrank_top] at hdim
  exact hr.ne hdim.symm

variable (M : Type) [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra T M] [ValuativeExtension T M]
  [Module.Finite T M] [IsGalois T M]
  (hdeg : Module.finrank T M = 3) (hres : residueDegree T M = 1)

include hdeg hres

/-- Conjugation changes the inducing character on at least one integral unit. -/
theorem exists_noninvariant_unit_of_wild_induced (χ : ContinuousQuasiChar M)
    (hw : irreducibleOnWildInertia T (induced T M χ)) :
    ∃ (g : M ≃ₐ[T] M) (x : Mˣ), x ∈ unitGroup M ∧
      χ (Units.map g.toAlgHom.toMonoidHom x) ≠ χ x := by
  by_contra! hinv
  let p := projection T M (galoisEmbedding T M)
  have hp : Nat.card (M ≃ₐ[T] M) = 3 := (IsGalois.card_aut_eq_finrank T M).trans hdeg
  refine not_wild_of_scalar_kernel T p hp (induced T M χ)
    (by rw [induced_finrank, hdeg]; decide) ?_ hw
  intro t ht hpt
  have hr : t ∈ (inclusion T M).range := by
    rw [inclusion_range_eq_ker, MonoidHom.mem_ker]
    exact hpt
  obtain ⟨h,rfl⟩ := hr
  have hu := recMap_mem_unitGroup_of_mem_inertia T _ ht
  rw [recMap_inclusion, mem_unitGroup_iff_ord_eq_zero, coe_normUnits,
    ord_norm, hres, one_smul] at hu
  refine ⟨_, scalar_of_conjugate_fixed (frame T M) (lift M χ) h ?_⟩
  intro y
  refine ⟨conjugation T M y h, inclusion_conjugation T M y h, ?_⟩
  rw [conjugation_lift, lift_apply]
  exact hinv _ _ ((mem_unitGroup_iff_ord_eq_zero M _).mpr hu)

/-- In the cyclic cubic step of conductor lowering the inducing Swan
conductor strictly exceeds the unique lower ramification break. -/
theorem break_lt_swan_of_wild_induced (hchar : residueCharacteristic T = 3)
    (pi : ringOfIntegers M) (hpi : (ValuativeRel.valuation M).IsUniformizer (pi:M))
    (b : ℕ) (hdiff : ord M (Polynomial.aeval (pi:M)
      (Polynomial.derivative (minpoly T (pi:M)))) = ((2*(b:ℤ)+2:ℤ):WithTop ℤ))
    (ξ : LocalQuasiCharData M) (hw : irreducibleOnWildInertia T (induced T M ξ.character)) :
    b < ξ.conductor - 1 := by
  letI : CharP (ResidueField T) 3 := by
    have h : ringChar (ResidueField T) = 3 := hchar
    exact h ▸ inferInstanceAs (CharP (ResidueField T) (ringChar (ResidueField T)))
  obtain ⟨g,x,hx,hne⟩ := exists_noninvariant_unit_of_wild_induced T M hdeg hres ξ.character hw
  have hg : g ≠ 1 := by
    rintro rfl
    exact hne rfl
  obtain ⟨j,hj,hbreak,hd⟩ := CyclicCubicDerivative.exists_break T M hdeg hres pi hpi g hg
  rw [hdiff, WithTop.coe_eq_coe] at hd
  have he : j = b := by omega
  subst j
  have hq : Units.map g.toAlgHom.toMonoidHom x / x ∈ unitFiltration M (b+1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_div_eq_div_val]
    exact CyclicCubicVariation.unit_quotient T M hdeg hres pi hpi g b hj hbreak hx
  by_contra! hle
  have ht := ξ.isConductor.trivial _ (unitFiltration_antitone M (by omega) hq)
  rw [map_div, div_eq_one] at ht
  exact hne ht

end GL3LLC.LocalWeil
