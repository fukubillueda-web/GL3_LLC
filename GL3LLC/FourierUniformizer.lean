import GL3LLC.StrictBetaNormalization

/-!
# Normalizing the Fourier parameter

Prime-to-three integral powers act bijectively on the principal units.
Thus for any element whose order is prime to three we can absorb its
principal-unit factor in a choice of uniformizer. For the Fourier
parameter tβ this order is 3-m, with either sign allowed.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

/-- The degree of the tame parameter in the two Fourier ranges. -/
abbrev r (m : ℕ) : ℕ := (3 - (m:ℤ)).natAbs

theorem r_pos (m : ℕ) (hp : ¬ 3 ∣ m) : 0 < r m := by
  unfold r
  omega

theorem r_prime_to_three (m : ℕ) (hp : ¬ 3 ∣ m) : ¬ 3 ∣ r m := by
  unfold r
  omega

theorem r_coprime (m : ℕ) (hp : ¬ 3 ∣ m) : Nat.Coprime (r m) m := by
  have h := Nat.prime_three.coprime_iff_not_dvd.mpr hp
  rcases le_total m 3 with hm | hm
  · rw [show r m = 3 - m by unfold r; omega, Nat.coprime_sub_self_left hm]
    exact h
  · rw [show r m = m - 3 by unfold r; omega, Nat.coprime_self_sub_left hm]
    exact h

section Principal

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] (hc : residueCharacteristic E = 3)

private def integralUnit (x : unitFiltration E 1) : ringOfIntegers E :=
  ⟨(x.val:E), (ord_nonneg_iff_mem_integer E _).mp
    ((mem_unitGroup_iff_ord_eq_zero E _).mp (unitFiltration_le_unitGroup E 1 x.property)).ge⟩

include hc

theorem principal_pow_bijective (k : ℕ) (hk : ¬ 3 ∣ k) :
    Function.Bijective (fun x : unitFiltration E 1 => x ^ k) := by
  constructor
  · change Function.Injective (powMonoidHom k : unitFiltration E 1 →* unitFiltration E 1)
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    let a := integralUnit E x
    have ha : residueMap E a = 1 := by
      rw [← map_one (residueMap E), residueMap_eq_residueMap_iff]
      exact (mem_unitFiltration_succ_iff_sub_mem_lattice E 0 _).mp x.property
    have hk' : (k : ResidueField E) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ResidueField E) (ringChar (ResidueField E))]
      change ¬ residueCharacteristic E ∣ k
      rwa [hc]
    have hs : (∑ i ∈ Finset.range k, a ^ i) ≠ 0 := by
      intro h
      have he := congrArg (residueMap E) h
      exact hk' (by simpa [map_sum,ha] using he)
    have hap : a ^ k = 1 := by
      apply Subtype.ext
      rw [Subring.coe_pow,Subring.coe_one]
      change (x.val:E)^k = 1
      rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow]
      change x ^ k = 1 at hx
      rw [hx]
      rfl
    have he := geom_sum_mul a k
    rw [hap,sub_self] at he
    have hone := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs)
    exact Subtype.ext (Units.ext (congrArg Subtype.val hone))
  · intro x
    obtain ⟨w,hw,hw',ho⟩ := StrictBetaNormalization.principal_root E hc k hk
      (integralUnit E x) 1 le_rfl ((mem_unitFiltration_succ_iff_sub_mem_lattice E 0 _).mp x.property)
    let u := Units.mk0 (w:E) ((ord_ne_top_iff E).mp (by rw [ho]; simp))
    refine ⟨⟨u,(mem_unitFiltration_succ_iff_sub_mem_lattice E 0 _).mpr hw'⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    exact hw

theorem principal_zpow_bijective (k : ℤ) (hk : ¬ 3 ∣ k.natAbs) :
    Function.Bijective (fun x : unitFiltration E 1 => x ^ k) := by
  have h := principal_pow_bijective E hc k.natAbs hk
  rcases Int.natAbs_eq k with he | he
  · rw [he]
    simpa only [zpow_natCast] using h
  · have h' := (Equiv.inv (unitFiltration E 1)).bijective.comp h
    rw [he]
    simp only [zpow_neg,zpow_natCast]
    exact h'

noncomputable def principalPower (k : ℤ) (hk : ¬ 3 ∣ k.natAbs) :
    unitFiltration E 1 ≃* unitFiltration E 1 :=
  MulEquiv.ofBijective (zpowGroupHom k) (principal_zpow_bijective E hc k hk)

@[simp] theorem principalPower_apply (k : ℤ) (hk : ¬ 3 ∣ k.natAbs) (x : unitFiltration E 1) :
    principalPower E hc k hk x = x ^ k := rfl

/-- Normalize an element of order k using a uniformizer corrected by a principal unit. -/
theorem normalize_order (k : ℤ) (hk : ¬ 3 ∣ k.natAbs)
    (b : E) (hb : ord E b = (k : WithTop ℤ)) :
    ∃ (u : Eˣ) (a : (ResidueField E)ˣ), ord E (u:E) = 1 ∧
      b = (teichmuller E a : E) * (u:E)^k := by
  obtain ⟨p,hp⟩ := exists_ord_eq E 1
  have hπ := (ord_eq_one_iff_isUniformizer E p).mp hp
  have hp' := ord_uniformizer_zpow E hπ k
  have hd : ord E (b/p^k) = 0 := by rw [ord_div,hb,hp']; simp
  let d : ringOfIntegers E := ⟨b/p^k,(ord_nonneg_iff_mem_integer E _).mp hd.ge⟩
  have hd' : residueMap E d ≠ 0 := by
    intro h
    have hm : b/p^k ∈ lattice E 1 := (residueMap_eq_zero_iff E d).mp h
    rw [mem_lattice,hd] at hm
    exact (not_le_of_gt zero_lt_one) hm
  let a := Units.mk0 _ hd'
  let t := teichmuller E a
  have ht : residueMap E t = residueMap E d := residueMap_teichmuller E _
  have ht0 : ord E (t:E) = 0 := by
    have h0 := (ord_nonneg_iff_mem_integer E _).mpr t.property
    have h1 : ¬ (t:E) ∈ lattice E 1 := mt (residueMap_eq_zero_iff E t).mpr (ht ▸ hd')
    rw [mem_lattice] at h1
    obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp ((lt_of_not_ge h1).trans_le le_top).ne
    rw [← hn] at h1 h0 ⊢
    norm_cast at h1 h0 ⊢
    omega
  have ht' := (ord_ne_top_iff E).mp (show ord E (t:E) ≠ ⊤ by rw [ht0]; simp)
  let s := Units.mk0 ((d:E) / (t:E)) ((ord_ne_top_iff E).mp (by
    change ord E ((b/p^k)/(t:E)) ≠ ⊤
    rw [ord_div,hd,ht0]
    simp))
  have hs : s ∈ unitFiltration E 1 := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice E 0]
    change (d:E)/(t:E) - 1 ∈ lattice E 1
    rw [div_sub_one ht', div_mem_lattice_iff E _ _ _ _ ht0,zero_add]
    exact (residueMap_eq_residueMap_iff E d t).mp ht.symm
  obtain ⟨v,hv⟩ := (principal_zpow_bijective E hc k hk).surjective ⟨s,hs⟩
  have hv' : (v.val:E)^k = b / p^k / (t:E) := by
    rw [← Units.val_zpow_eq_zpow_val, ← Subgroup.coe_zpow]
    exact congrArg (fun y : unitFiltration E 1 => (y.val:E)) hv
  let π := Units.mk0 p hπ.ne_zero
  refine ⟨v.val * π,a,?_,?_⟩
  · rw [Units.val_mul,ord_mul,(mem_unitGroup_iff_ord_eq_zero E _).mp
      (unitFiltration_le_unitGroup E 1 v.property),zero_add]
    exact hp
  · change b = (t:E) * ((v.val:E) * p)^k
    rw [mul_zpow,hv',← mul_assoc,mul_div_cancel₀ _ ht',div_mul_cancel₀ _ (zpow_ne_zero k hπ.ne_zero)]

end Principal

section Cubic

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (t : Fˣ) (ht : ord F (t:F) = 1)
  (m : ℕ) (hp : ¬ 3 ∣ m) (β : E) (hβ : ord E β = ((-(m:ℤ)) : WithTop ℤ))

include hdeg hres ht hβ

theorem parameter_order :
    ord E (algebraMap F E (t:F) * β) = ((3 - (m:ℤ)) : WithTop ℤ) := by
  have hram := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hdeg,hres,mul_one] at hram
  rw [ord_mul,ord_algebraMap,← hram,ht,hβ]
  norm_cast

variable [CharP F 3]
include hp

/-- The normalized parameter b = tβ, with the signed exponent 3-m. -/
theorem exists_uniformizer :
    ∃ (u : Eˣ) (b₀ : (ResidueField E)ˣ), ord E (u:E) = 1 ∧
      algebraMap F E (t:F) * β = (teichmuller E b₀ : E) * (u:E)^(3-(m:ℤ)) := by
  haveI : CharP (ResidueField F) 3 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
    rw [← map_natCast (residueMap F), CharP.cast_eq_zero (ringOfIntegers F) 3, map_zero]
  have hc : residueCharacteristic E = 3 :=
    (residueCharacteristic_extension_eq F E).trans (ringChar.eq _ 3)
  exact normalize_order E hc (3-(m:ℤ)) (r_prime_to_three m hp) _
    (parameter_order F E hdeg hres t ht m β hβ)

/-- In the upper range take the inverse parameter to make the exponent positive. -/
theorem exists_tame_uniformizer :
    let b := algebraMap F E (t:F) * β
    ∃ (u : Eˣ) (a : (ResidueField E)ˣ), ord E (u:E) = 1 ∧
      (if m < 3 then b else b⁻¹) = (teichmuller E a : E) * (u:E)^(r m) := by
  obtain ⟨u,b₀,hu,he⟩ := exists_uniformizer F E hdeg hres t ht m hp β hβ
  dsimp only
  split_ifs with hm
  · refine ⟨u,b₀,hu,?_⟩
    rw [he,show 3-(m:ℤ) = (r m:ℤ) by unfold r; omega,zpow_natCast]
  · refine ⟨u,b₀⁻¹,hu,?_⟩
    have hi : (teichmuller E (b₀⁻¹ : (ResidueField E)ˣ) : E) =
        (teichmuller E b₀ : E)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← Subring.coe_mul, ← map_mul, Units.inv_mul, map_one,Subring.coe_one]
    rw [he,show 3-(m:ℤ) = -(r m:ℤ) by unfold r; omega,zpow_neg,zpow_natCast,
      mul_inv_rev,inv_inv,hi,mul_comm]

end Cubic

end GL3LLC.Fourier
