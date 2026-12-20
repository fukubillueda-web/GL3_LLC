import GL3LLC.ManuscriptLocalAudit

/-!
# A local proof of the dyadic lemma used in BH06 §50

The proof in §48.5 invokes all places of a cyclotomic number field.
On the middle unit layer conjugation of the Hasse function is translation.
This argument also works for local fields of characteristic two.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Dyadic
open scoped ComplexConjugate

theorem hasse_eighth {k : Type} [Field k] [Fintype k] [CharP k 2]
    {ψ : FiniteAddChar k} (hψ : ψ ≠ 1) (f : HasseFunction k ψ) :
    f.sumPhase ^ 8 = 1 := by
  let χ : FiniteAddChar k := ψ.compAddMonoidHom (frobenius k 2).toAddMonoidHom
  let a := finiteAddCharCoefficient ψ hψ χ
  have hpair (x : k) : ψ (a*x) = ψ (x*x) := by
    rw [show ψ (a*x) = χ x from finiteAddCharCoefficient_apply ψ hψ χ x]
    change ψ (x^2) = _
    rw [sq]
  have h (x : k) : f x * f x * ψ (x*x) = 1 := by
    rw [← f.map_add,CharTwo.add_self_eq_zero,f.map_zero]
  have h4 (x : k) : f x ^ 4 = 1 := by
    have e : ψ (x*x) * ψ (x*x) = 1 := by
      rw [← AddChar.map_add_eq_mul,CharTwo.add_self_eq_zero,AddChar.map_zero_eq_one]
    calc
      _ = (f x * f x * ψ (x*x))^2 := by
        rw [mul_pow,sq (ψ _),e,mul_one]
        ring
      _ = _ := by rw [h,one_pow]
  have hs : (f.translate a).sum = conj f.sum := by
    rw [HasseFunction.sum,HasseFunction.sum,map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [HasseFunction.translate_apply,hpair,← Complex.inv_eq_conj (f.norm_apply x)]
    apply mul_left_cancel₀ (f.ne_zero x)
    rw [← mul_assoc,h,mul_inv_cancel₀ (f.ne_zero x)]
  have ht := f.sumPhase_translate hψ a
  have he : (f.sumPhase)⁻¹ = (f a)⁻¹ * f.sumPhase := by
    rw [← ht,HasseFunction.sumPhase,HasseFunction.sumPhase,Complex.inv_eq_conj (phase_norm _),hs,phase_conj]
  have hn : f.sumPhase ≠ 0 := norm_ne_zero_iff.mp (by rw [HasseFunction.sumPhase,phase_norm]; simp)
  have h2 : f.sumPhase ^ 2 = f a := by
    field_simp [hn,f.ne_zero a] at he
    exact he.symm
  rw [show (8 : ℕ) = 2*4 by decide,pow_mul,h2,h4]

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 2]

theorem q_power : ∃ n : ℕ, residueCard F = 2^n := by
  letI := residueFieldFintype F
  obtain ⟨n,_,h⟩ := FiniteField.card (ResidueField F) 2
  exact ⟨n,h⟩

def TwoPower (z : ℂ) : Prop := ∃ e : ℕ, z ^ (2^e : ℕ) = 1

theorem TwoPower.mul {a b : ℂ} (ha : TwoPower a) (hb : TwoPower b) : TwoPower (a*b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  refine ⟨i+j,?_⟩
  rw [mul_pow,pow_add,pow_mul,hi,one_pow,mul_comm (2^i : ℕ),pow_mul,hj,one_pow,one_mul]

theorem principal (χ : LocalQuasiCharData F) (hm : 1 < χ.conductor) (u : Fˣ)
    (hu : u ∈ unitFiltration F 1) : TwoPower (χ.character u : ℂ) := by
  obtain ⟨d,hd⟩ := q_power F
  let v : unitFiltration F 1 := ⟨u,hu⟩
  have e := pow_card_eq_one' (x := unitFiltrationQuotientMk F hm.le v)
  rw [unitFiltrationQuotient_card, if_neg (by decide : (1 : ℕ) ≠ 0), hd, ← pow_mul,
    ← map_pow,unitFiltrationQuotientMk_eq_one_iff] at e
  have h := χ.isConductor.trivial _ e
  refine ⟨d*(χ.conductor-1),?_⟩
  change χ.character (u ^ (2^(d*(χ.conductor-1)) : ℕ)) = 1 at h
  rw [map_pow] at h
  exact congrArg Units.val h

theorem additive (ψ : LocalAddCharData F) (c : Fˣ) : TwoPower (ψ.character (c:F) : ℂ) := by
  let i := min (unitOrder F c) (-ψ.conductor)
  have hi : i ≤ -ψ.conductor := min_le_right _ _
  let x : lattice F i := ⟨c, by
    rw [mem_lattice,ord_coe_eq_unitOrder]
    exact WithTop.coe_le_coe.mpr (min_le_left _ _)⟩
  obtain ⟨d,hd⟩ := q_power F
  have e := card_nsmul_eq_zero' (x := latticeQuotientMk F hi x)
  rw [latticeQuotient_card,hd, ← pow_mul, ← map_nsmul,latticeQuotientMk_eq_zero_iff] at e
  let k := d*(-ψ.conductor-i).toNat
  have h := ψ.isConductor.trivial _ e
  change ψ.character.toAddChar ((2^k : ℕ) • (c:F)) = 1 at h
  rw [AddChar.map_nsmul_eq_pow] at h
  exact ⟨k,congrArg Units.val h⟩

omit [CharP (ResidueField F) 2] in
theorem annihilator (ψ : LocalAddCharData F) (i : ℤ) (x : F)
    (h : ∀ y ∈ lattice F i, ψ.character (x*y) = 1) :
    ((-ψ.conductor-i:ℤ) : WithTop ℤ) ≤ ord F x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hx)
  rw [← hj,WithTop.coe_le_coe,sub_le_iff_le_add]
  apply ψ.isConductor.minimal
  intro y hy
  rw [← mul_div_cancel₀ y hx]
  apply h
  rw [mem_lattice,ord_div,← hj]
  rw [mem_lattice, WithTop.coe_add] at hy
  by_cases hzero : y = 0
  · simp [hzero]
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hzero)
  rw [← hk] at hy ⊢
  norm_cast at hy ⊢
  omega

omit [CharP (ResidueField F) 2] in
theorem last (ψ : LocalAddCharData F) (χ : LocalQuasiCharData F)
    (hm : 1 < χ.conductor) (δ c : Fˣ)
    (hc : ord F (c:F) = ((-((χ.conductor:ℤ)+ψ.conductor)) : WithTop ℤ))
    (hl : ∀ u ∈ unitFiltration F ((χ.conductor-1)/2+1),
      χ.character u = ψ.character ((c:F)*((u:F)-1)))
    (hδ : ∀ u ∈ unitFiltration F (χ.conductor-1),
      χ.character u = ψ.character ((δ:F)*((u:F)-1))) :
    δ / c ∈ unitFiltration F 1 := by
  have e : ∀ y ∈ lattice F ((χ.conductor-1:ℕ):ℤ), ψ.character (((δ:F)-c)*y) = 1 := by
    intro y hy
    let u := positiveUnitOfLattice F (show 0 < χ.conductor-1 by omega) ⟨y,hy⟩
    have hu : (u.val:F) - 1 = y := by rw [show (u.val:F) = 1+y from rfl,add_sub_cancel_left]
    have ee := hδ _ u.property
    have hk : u.val ∈ unitFiltration F ((χ.conductor-1)/2+1) := by
      rw [mem_unitFiltration_succ_iff_ord,hu]
      exact le_trans (WithTop.coe_le_coe.mpr (by omega)) ((mem_lattice F).mp hy)
    rw [hl _ hk,hu] at ee
    apply mul_right_cancel (b := ψ.character ((c:F)*y))
    rw [one_mul, ← ContinuousAddChar.map_add_eq_mul,sub_mul,sub_add_cancel,ee]
  have hall := annihilator F ψ _ _ e
  rw [show (1:ℕ) = 0+1 by rfl,mem_unitFiltration_succ_iff_ord,Units.val_div_eq_div_val,
    div_sub_one c.ne_zero,ord_div,hc]
  by_cases hz : (δ:F) - c = 0
  · simp [hz]
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hz)
  rw [← hk] at hall ⊢
  norm_cast at hall ⊢
  omega

omit [CharP (ResidueField F) 2] in
theorem linearizer (χ : LocalQuasiCharData F) (ψ : LocalAddCharData F)
    (Γ : AdmissibleGamma F χ ψ) (hm : 1 < χ.conductor) :
    ∃ c : Fˣ, ord F (c:F) = ((-((χ.conductor:ℤ)+ψ.conductor)) : WithTop ℤ) ∧
      ∀ u ∈ unitFiltration F ((χ.conductor-1)/2+1),
        χ.character u = ψ.character ((c:F)*((u:F)-1)) := by
  have hr : IsLamprechtStationaryDepth χ.conductor ((χ.conductor-1)/2+1) :=
    ⟨by omega,by omega,by omega⟩
  obtain ⟨z,hz⟩ := latticeQuotientMk_surjective F
    (sub_le_sub_left hr.int_le_conductor (χ.conductor:ℤ))
    (stationaryNumeratorClass F χ ψ (χ.conductor:ℤ) hr Γ Γ.property)
  have hv := stationaryNumeratorClass_representative_ord F χ ψ _ hr Γ Γ.property z hz
  have hv' : ord F (z:F) = 0 := hv.trans (by simp)
  let c : Fˣ := Units.mk0 (z:F) ((ord_ne_top_iff F).mp (by rw [hv']; simp)) / Γ.val
  refine ⟨c,?_,?_⟩
  · rw [show (c:F) = (z:F)/(Γ.val:F) from Units.val_div_eq_div_val _ _]
    simp [hv',Γ.property]
  intro u hu
  let x : lattice F (((χ.conductor-1)/2+1:ℕ):ℤ) :=
    ⟨(u:F)-1,(mem_lattice F).mpr ((mem_unitFiltration_succ_iff_ord F _ _).mp hu)⟩
  have he : (positiveUnitOfLattice F hr.pos x : Fˣ) = u := by
    apply Units.ext
    rw [coe_positiveUnitOfLattice]
    exact add_sub_cancel 1 (u:F)
  have h := stationaryNumeratorClass_linearization F χ ψ _ hr Γ Γ.property z hz x
  rw [he,mul_div_right_comm] at h
  rw [show (c:F) = (z:F)/(Γ.val:F) from Units.val_div_eq_div_val _ _]
  exact h

private theorem odd (psi : LocalAddCharData F) (nu : LocalQuasiCharData F)
    (a : ℕ) (hm : nu.conductor = 2*a+1) (hl : 1 < nu.conductor)
    (c : Fˣ) (hc : ord F (c : F) = ((-((nu.conductor:ℤ)+psi.conductor)) : WithTop ℤ))
    (hlin : ∀ u ∈ unitFiltration F (a+1),
      nu.character u = psi.character ((c : F) * ((u:F) - 1)))
    (Gamma : AdmissibleGamma F nu psi) :
    ∃ g : ℂ, g^8 = 1 ∧ deltaFinite nu psi Gamma =
      (nu.character c : ℂ)⁻¹ * (psi.character (c : F) : ℂ) * g := by
  letI := residueFieldFintype F
  obtain ⟨x,hx⟩ := exists_ord_eq F (a:ℤ)
  let δ : Fˣ := Units.mk0 x ((ord_ne_top_iff F).mp (by rw [hx];simp))
  have hδ : ord F (δ : F) = ((a:ℤ) : WithTop ℤ) := hx
  let hr := lamprechtFormula_stationaryDepth F nu a 1 (by omega) hm hl
  have hb : ord F (((Gamma : Fˣ) : F) * (c : F)) = 0 := by
    rw [ord_mul, Gamma.property, hc]
    norm_cast
    omega
  let b : lattice F ((nu.conductor : ℤ) - (nu.conductor : ℤ)) :=
    ⟨((Gamma : Fˣ) : F) * (c : F), by rw [mem_lattice, hb, sub_self]; simp⟩
  have hclass : latticeQuotientMk F (sub_le_sub_left hr.int_le_conductor (nu.conductor : ℤ)) b =
      stationaryNumeratorClass F nu psi (nu.conductor : ℤ) hr Gamma Gamma.property := by
    apply (latticeQuotientMk_eq_stationaryNumeratorClass_iff
      F nu psi (nu.conductor : ℤ) hr Gamma Gamma.property b).mpr
    intro x
    have hu := hlin (positiveUnitOfLattice F hr.pos x) (positiveUnitOfLattice F hr.pos x).property
    have harg : (b : F) * (x : F) / ((Gamma : Fˣ) : F) = (c : F) * (x : F) := by
      dsimp [b]
      field_simp [Units.ne_zero (Gamma : Fˣ)]
    rw [harg]
    simpa only [coe_positiveUnitOfLattice, add_sub_cancel_left] using hu
  have hrep : lamprechtStationaryRepresentativeUnit F nu psi hr Gamma b hclass =
      (Gamma : Fˣ) * c := by
    apply Units.ext
    rfl
  have hfactor : (nu.character (Gamma : Fˣ) : ℂ) *
      lamprechtElementaryFactor F nu psi Gamma ((Gamma : Fˣ) * c) =
      (nu.character c : ℂ)⁻¹ * (psi.character (c : F) : ℂ) := by
    rw [lamprechtElementaryFactor]
    have harg : ((((Gamma : Fˣ) * c : Fˣ) : F) / ((Gamma : Fˣ) : F)) = (c : F) := by simp
    rw [harg]
    simp only [map_mul, Units.val_mul]
    field_simp [Units.ne_zero (nu.character (Gamma : Fˣ)), Units.ne_zero (nu.character c)]
  refine ⟨(lamprechtHasseFunction F nu psi a hm hl Gamma δ hδ b hclass).sumPhase, ?_, ?_⟩
  · exact hasse_eighth (lamprechtResidualAddChar_ne_one F nu psi a hm hl Gamma δ hδ b hclass) _
  rw [lamprechtOdd F nu psi a hm hl Gamma δ hδ b hclass,hrep,hfactor]

/-- BH06, §48.5, without the number-field product formula. The coefficient
is prescribed only on the last unit layer. There is no normalization
restriction on the additive character. -/
theorem root (χ : LocalQuasiCharData F) (ψ : LocalAddCharData F)
    (Γ : AdmissibleGamma F χ ψ) (hm : 1 < χ.conductor) (δ : Fˣ)
    (hδ : ∀ u ∈ unitFiltration F (χ.conductor-1),
      χ.character u = ψ.character ((δ:F)*((u:F)-1))) :
    TwoPower ((χ.character δ:ℂ) * deltaFinite χ ψ Γ) := by
  obtain ⟨c,hc,hl⟩ := linearizer F χ ψ Γ hm
  have h₁ := principal F χ hm (δ/c) (last F ψ χ hm δ c hc hl hδ)
  have h₂ := h₁.mul (additive F ψ c)
  rw [map_div,Units.val_div_eq_div_val,div_eq_mul_inv] at h₂
  rcases Nat.even_or_odd χ.conductor with ⟨r,hr⟩|⟨r,hr⟩
  · rw [show (χ.conductor-1)/2+1 = r by omega] at hl
    rw [StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even F χ ψ r (by omega) hm c
      (by simpa using hc) hl Γ,← mul_assoc]
    exact h₂
  · rw [show (χ.conductor-1)/2+1 = r+1 by omega] at hl
    obtain ⟨g,hg,he⟩ := odd F ψ χ r (by omega) hm c hc hl Γ
    rw [he,← mul_assoc,← mul_assoc]
    exact h₂.mul ⟨3,hg⟩

end GL3LLC.Dyadic

#print axioms GL3LLC.Dyadic.root
