import GL3LLC.CloseMultiplicative
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Restriction of a pointed comparison of truncated rings

A pointed isomorphism preserves each intermediate ideal of the truncated
valuation rings. It therefore gives compatible isomorphisms at every
smaller depth, in particular at the residue field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

noncomputable section

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} (C : Proximity F K n) (d : ℕ) (hd : d ≤ n)

private def restrictHom : Trunc F d →+* Trunc K d :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal (ringOfIntegers K)) hd).comp
      (C.iso.toRingHom.comp (reduce F n))) (by
      intro u hu
      obtain ⟨v,hv⟩ := reduce_surjective K n (C.iso (reduce F n u))
      change Ideal.Quotient.factorPow _ hd (C.iso (reduce F n u)) = 0
      rw [← hv]
      change reduce K d v = 0
      rw [reduce, Ideal.Quotient.eq_zero_iff_mem,
        LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice]
      exact (C.lattice_iff hv.symm hd).mp
        ((LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice F d u).mp hu))

private theorem restrictHom_apply {u : ringOfIntegers F} {v : ringOfIntegers K}
    (h : C.iso (reduce F n u) = reduce K n v) :
    C.restrictHom d hd (reduce F d u) = reduce K d v :=
  congrArg (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal (ringOfIntegers K)) hd) h

private theorem restrictHom_left :
    (C.symm.restrictHom d hd).comp (C.restrictHom d hd) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  obtain ⟨u,rfl⟩ := reduce_surjective F d x
  obtain ⟨v,hv⟩ := reduce_surjective K n (C.iso (reduce F n u))
  rw [RingHom.comp_apply, C.restrictHom_apply d hd hv.symm]
  exact C.symm.restrictHom_apply d hd (C.iso.symm_apply_eq.mpr hv)

/-- Descent of a pointed comparison to any smaller precision. -/
def restrict : Proximity F K d where
  left := C.left
  right := C.right
  ord_left := C.ord_left
  ord_right := C.ord_right
  iso := RingEquiv.ofRingHom (C.restrictHom d hd) (C.symm.restrictHom d hd)
    (C.symm.restrictHom_left d hd) (C.restrictHom_left d hd)
  uniformizer := C.restrictHom_apply d hd C.uniformizer

theorem restrict_apply {u : ringOfIntegers F} {v : ringOfIntegers K}
    (h : C.iso (reduce F n u) = reduce K n v) :
    (C.restrict d hd).iso (reduce F d u) = reduce K d v :=
  C.restrictHom_apply d hd h

@[simp] theorem restrict_left : (C.restrict d hd).left = C.left := rfl
@[simp] theorem restrict_right : (C.restrict d hd).right = C.right := rfl
@[simp] theorem restrict_leftUnit : (C.restrict d hd).leftUnit = C.leftUnit := rfl
@[simp] theorem restrict_rightUnit : (C.restrict d hd).rightUnit = C.rightUnit := rfl
@[simp] theorem restrict_symm : (C.restrict d hd).symm = C.symm.restrict d hd := rfl

private theorem ext_iso {D : Proximity F K n} (hl : C.left = D.left)
    (hr : C.right = D.right) (hi : C.iso = D.iso) : C = D := by
  cases C
  cases D
  congr

@[simp] theorem restrict_self : C.restrict n le_rfl = C := by
  refine ext_iso _ rfl rfl (RingEquiv.ext fun x => ?_)
  obtain ⟨u,rfl⟩ := reduce_surjective F n x
  obtain ⟨v,hv⟩ := reduce_surjective K n (C.iso (reduce F n u))
  exact (C.restrict_apply n le_rfl hv.symm).trans hv

@[simp] theorem restrict_restrict (e : ℕ) (he : e ≤ d) :
    (C.restrict d hd).restrict e he = C.restrict e (he.trans hd) := by
  refine ext_iso _ rfl rfl (RingEquiv.ext fun x => ?_)
  obtain ⟨u,rfl⟩ := reduce_surjective F e x
  obtain ⟨v,hv⟩ := reduce_surjective K n (C.iso (reduce F n u))
  exact ((C.restrict d hd).restrict_apply e he (C.restrict_apply d hd hv.symm)).trans
    (C.restrict_apply e (he.trans hd) hv.symm).symm

/-- The reduction maps commute with the two pointed ring isomorphisms. -/
theorem restrict_factor (x : Trunc F n) :
    (C.restrict d hd).iso
      (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal (ringOfIntegers F)) hd x) =
      Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal (ringOfIntegers K)) hd (C.iso x) := by
  obtain ⟨u,rfl⟩ := reduce_surjective F n x
  rfl

private def residueAtOne (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] : Trunc L 1 ≃+* ResidueField L :=
  Ideal.quotEquivOfEq (pow_one (IsLocalRing.maximalIdeal (ringOfIntegers L)))

/-- Comparison of residue fields at positive precision. -/
def residueEquiv (hn : 0 < n) : ResidueField F ≃+* ResidueField K :=
  (residueAtOne F).symm.trans (((C.restrict 1 hn).iso).trans (residueAtOne K))

theorem residueEquiv_apply (hn : 0 < n) {u : ringOfIntegers F} {v : ringOfIntegers K}
    (h : C.iso (reduce F n u) = reduce K n v) :
    C.residueEquiv hn (residueMap F u) = residueMap K v :=
  congrArg (residueAtOne K) (C.restrict_apply 1 hn h)

@[simp] theorem residueEquiv_symm (hn : 0 < n) :
    (C.residueEquiv hn).symm = C.symm.residueEquiv hn := rfl

@[simp] theorem residueEquiv_restrict (hp : 0 < d) :
    (C.restrict d hd).residueEquiv hp = C.residueEquiv (hp.trans_le hd) := by
  unfold residueEquiv
  rw [restrict_restrict]

include C in
theorem residueCard_eq (hn : 0 < n) : residueCard F = residueCard K := by
  letI := residueFieldFintype F
  letI := residueFieldFintype K
  exact Fintype.card_congr (C.residueEquiv hn).toEquiv

theorem rel_restrict {x : Fˣ} {y : Kˣ} (h : C.Rel x y) : (C.restrict d hd).Rel x y := by
  obtain ⟨i,u,v,hu,hv,hx,hy,h⟩ := h
  exact ⟨i,u,v,hu,hv,hx,hy,C.restrict_apply d hd h⟩

theorem compatible_of_restrict {ν : ContinuousQuasiChar F} {η : ContinuousQuasiChar K}
    (h : (C.restrict d hd).Compatible ν η) : C.Compatible ν η :=
  fun x y he => h x y (C.rel_restrict d hd he)

theorem compatible_restrict (hp : 0 < d) {ν : ContinuousQuasiChar F} {η : ContinuousQuasiChar K}
    (hν : (canonicalLocalQuasiCharData F ν).conductor ≤ d) (h : C.Compatible ν η) :
    (C.restrict d hd).Compatible ν η := by
  obtain ⟨η',_,h'⟩ := (C.restrict d hd).exists_compatible hp ν hν
  have he := C.compatible_unique (hp.trans_le hd) h (C.compatible_of_restrict d hd h')
  exact he.symm ▸ h'

/-- The shorter additive window is embedded by multiplying by the
power of the uniformizer corresponding to the discarded digits. -/
theorem compatibleAdd_restrict {ψ : LocalAddCharData F} {φ : LocalAddCharData K}
    (h : C.CompatibleAdd ψ φ) : (C.restrict d hd).CompatibleAdd ψ φ := by
  intro u v huv
  obtain ⟨w,hw⟩ := reduce_surjective K n (C.iso (reduce F n u))
  have he : reduce K d w = reduce K d v := (C.restrict_apply d hd hw.symm).symm.trans huv
  have hp : reduce K n (C.right ^ (n-d) * w) = reduce K n (C.right ^ (n-d) * v) := by
    rw [reduce_eq_iff, Subring.coe_mul, Subring.coe_mul, ← mul_sub, Subring.coe_pow]
    have hs := (reduce_eq_iff K d w v).mp he
    have ht : (C.right : K) ^ (n-d) ∈ lattice K ((n-d : ℕ) : ℤ) := by
      rw [mem_lattice, ord_pow, C.ord_right]
      simp
    exact lattice_antitone K (by omega) (mul_mem_lattice K ht hs)
  have hm : C.iso (reduce F n (C.left ^ (n-d) * u)) = reduce K n (C.right ^ (n-d) * v) := by
    rw [← hp, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, C.uniformizer, hw]
  have hh := h _ _ hm
  have hl : (C.left : F) ≠ 0 := C.leftUnit.ne_zero
  have hr : (C.right : K) ≠ 0 := C.rightUnit.ne_zero
  simp only [Subring.coe_mul, Subring.coe_pow, ← mul_assoc, ← zpow_natCast,
    ← zpow_add₀ hl, ← zpow_add₀ hr, show 1 - (n : ℤ) + ((n-d : ℕ) : ℤ) = 1 - (d : ℤ)
      by omega] at hh
  exact hh

end
end GL3LLC.CloseFields.Proximity
