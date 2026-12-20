import GL3LLC.FourierTameAdapted

/-!
# A commuting square with a monomial Fourier parameter

Normalize the product T·B^a at its signed order 3−am by an order-one
change of coordinate. Since this order is coprime to a, the leading
constant can be adjusted to an a-th power. Substituting a monomial of
order a then makes T·B^a the a-th power of the new Fourier parameter.
Dividing that parameter by the substituted B yields the cubic map V.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.LaurentEmbedding

open HahnSeries WittPolar

noncomputable section

variable {k : Type} [Field k]

private theorem embed_ext_positive (f g : k⸨X⸩ →ₐ[k] k⸨X⸩)
    (hf : ∀ x : k⸨X⸩, 0 < x.order → x.order ≤ (f x).order)
    (hg : ∀ x : k⸨X⸩, 0 < x.order → x.order ≤ (g x).order)
    (hx : f (single 1 1) = g (single 1 1)) : ∀ x, f x = g x := by
  intro x
  ext i
  let j := max (i+1) 1
  have hc (h : k⸨X⸩ →ₐ[k] k⸨X⸩) (hh : ∀ t : k⸨X⸩, 0 < t.order → t.order ≤ (h t).order) :
      (h x).coeff i = (h (truncLT j x)).coeff i := by
    by_cases ht : x = truncLT j x
    · exact congrArg (fun y => (h y).coeff i) ht
    have hj : j ≤ (x - truncLT j x).order := by
      apply WithTop.coe_le_coe.mp
      rw [order_eq_orderTop_of_ne_zero (sub_ne_zero.mpr ht), le_orderTop_iff_forall]
      intro d hd
      rw [coeff_sub, HahnSeries.coeff_truncLT, if_pos (WithTop.coe_lt_coe.mp hd), sub_self]
    rw [← sub_eq_zero, ← coeff_sub, ← map_sub]
    have hj' : 0 < j := by unfold j; omega
    have hij : i < j := by unfold j; omega
    exact coeff_eq_zero_of_lt_order ((hij.trans_le hj).trans_le (hh _ (hj'.trans_le hj)))
  rw [hc f hf, hc g hg, trunc_sum, map_sum, map_sum]
  have he : ∀ d : ℤ, f (single d (x.coeff d)) = g (single d (x.coeff d)) := by
    intro d
    have h : single d (x.coeff d) = algebraMap k k⸨X⸩ (x.coeff d) * (single d 1 : k⸨X⸩) := by
      rw [LaurentSeries.algebraMap_apply, C_apply, single_mul_single, zero_add, mul_one]
    rw [h, RatFunc.single_zpow, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      map_zpow₀, map_zpow₀, hx]
  simp only [he]

private theorem embed_nondecreasing (U : k⸨X⸩) (hU : 0 < U.order)
    (x : k⸨X⸩) (hx : 0 < x.order) : x.order ≤ (embed U hU x).order := by
  rw [embed_order]
  simpa using mul_le_mul_of_nonneg_right (by omega : 1 ≤ U.order) hx.le

/-- Composition of substitutions is determined by the image of the variable. -/
theorem embed_comp (U T V : k⸨X⸩) (hU : 0 < U.order) (hT : 0 < T.order)
    (hV : 0 < V.order) (h : embed U hU T = V) (x : k⸨X⸩) :
    embed U hU (embed T hT x) = embed V hV x := by
  apply embed_ext_positive ((embed U hU).comp (embed T hT)) (embed V hV) _
    (embed_nondecreasing V hV) _ x
  · intro y hy
    have he := embed_nondecreasing T hT y hy
    exact he.trans (embed_nondecreasing U hU _ (hy.trans_le he))
  · rw [AlgHom.comp_apply, embed_X, embed_X, h]

/-- A parameter of order one can be sent to any parameter of positive
order by a substitution of that same order. -/
theorem change_uniformizer (W : k⸨X⸩) (hW : W.order = 1)
    (D : k⸨X⸩) (hD : 0 < D.order) :
    ∃ (U : k⸨X⸩) (hU : 0 < U.order), U.order = D.order ∧ embed U hU W = D := by
  have hw : 0 < W.order := by omega
  have hd : Module.finrank k⸨X⸩ (Extension W hw) = 1 := by rw [Extension.degree, hW]; rfl
  have hs : Function.Surjective (embed W hw) := by
    intro y
    obtain ⟨z,hz⟩ := (Module.Free.bijective_algebraMap_of_finrank_eq_one hd).2
      (Extension.identify W hw y)
    exact ⟨z,(Extension.identify W hw).injective hz⟩
  obtain ⟨S,hs⟩ := hs (single 1 1)
  have hS' := congrArg order hs
  rw [embed_order, hW, one_mul, order_single one_ne_zero] at hS'
  have hS : 0 < S.order := by omega
  have hinv : embed S hS W = single 1 1 := by
    apply (embed W hw).injective
    change embed W hw (embed S hS W) = embed W hw (single 1 1)
    rw [embed_X]
    apply embed_ext_positive ((embed W hw).comp (embed S hS)) (AlgHom.id k k⸨X⸩) _
      (fun _ _ => le_rfl) _ W
    · intro y hy
      have he := embed_nondecreasing S hS y hy
      exact he.trans (embed_nondecreasing W hw _ (hy.trans_le he))
    · rw [AlgHom.comp_apply, embed_X, hs]; rfl
  have ho : (embed D hD S).order = D.order := by rw [embed_order, hS', mul_one]
  have hU : 0 < (embed D hD S).order := hD.trans_eq ho.symm
  refine ⟨embed D hD S,hU,ho,?_⟩
  rw [← embed_comp D S _ hD hS hU rfl, hinv, embed_X]

end
end GL3LLC.LaurentEmbedding

namespace GL3LLC.Fourier.TamePower

open LaurentEmbedding WittPolar HahnSeries CloseFields

noncomputable section

variable {k : Type} [Field k] (a : ℕ) (ha : 0 < a) (hp : ¬ 3 ∣ a)

include hp in
/-- Adjust the leading coefficient in degree 3−am. -/
private theorem adjust_constant (m : ℕ) (d : kˣ) :
    ∃ b c : kˣ, d * b ^ (3 - ((a*m : ℕ) : ℤ)) = c ^ a := by
  have h : IsCoprime (3 : ℤ) (a : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr hp
  obtain ⟨i,j,hij⟩ := h
  refine ⟨d ^ (-i), d ^ (j + i*m), ?_⟩
  have he : 1 + -i * (3 - ((a*m : ℕ) : ℤ)) = (j + i*m) * a := by
    rw [Nat.cast_mul]
    linear_combination -hij
  rw [← zpow_mul, ← zpow_natCast, ← zpow_mul, ← he, zpow_add, zpow_one]

private theorem monomial_identity (m : ℕ) (d b c : kˣ)
    (hc : d * b ^ (3 - ((a*m : ℕ) : ℤ)) = c ^ a) :
    C (d : k) * (single (a : ℤ) (b:k) : k⸨X⸩) ^ (3 - ((a*m : ℕ) : ℤ)) =
      criticalB (a*m) c ^ a := by
  let s := 3 - ((a*m : ℕ):ℤ)
  have h : (single (a : ℤ) (b:k) : k⸨X⸩) = C (b:k) * (single 1 1 : k⸨X⸩) ^ (a : ℤ) := by
    rw [← RatFunc.single_zpow, C_apply, single_mul_single, zero_add, mul_one]
  have he : (d : k) * (b:k)^s = (c:k)^a := by
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val] using
      congrArg Units.val hc
  change C (d:k) * _ ^ s = _
  rw [h, mul_zpow, ← mul_assoc, ← map_zpow₀, ← map_mul, he, map_pow, criticalB_eq,
    mul_pow, ← zpow_mul, zpow_mul', zpow_natCast]

variable [Finite k] [CharP k 3]

include hp ha in
theorem exists_critical_power (m : ℕ) (hm : ¬ 3 ∣ m) (x : k⸨X⸩)
    (hx : ord k⸨X⸩ x = ↑(3 - ((a*m : ℕ):ℤ))) :
    ∃ (U : k⸨X⸩) (hU : 0 < U.order) (c : kˣ),
      U.order = (a : ℤ) ∧ embed U hU x = criticalB (a*m) c ^ a := by
  have hpm : ¬ 3 ∣ a*m := mt Nat.prime_three.dvd_mul.mp (not_or.mpr ⟨hp,hm⟩)
  obtain ⟨w,z,hw,hx'⟩ := normalize_order k⸨X⸩ (ringChar.eq _ 3) _
    (r_prime_to_three (a*m) hpm) x hx
  let d : kˣ := Units.map (laurentResidue k).symm.toRingHom.toMonoidHom z
  have hd : (teichmuller k⸨X⸩ z : k⸨X⸩) = C (d:k) := by
    have hd' : laurentResidue k (d:k) = (z : ResidueField k⸨X⸩) :=
      (laurentResidue k).apply_symm_apply _
    rw [← hd', laurent_teichmuller, laurentIntegers_coe, ofPowerSeries_C]
  have hw' : (w : k⸨X⸩).order = 1 := by
    rw [ord_laurent w.ne_zero] at hw
    exact WithTop.coe_eq_coe.mp hw
  obtain ⟨b,c,hc⟩ := adjust_constant a hp m d
  have ho : (single (a : ℤ) (b:k) : k⸨X⸩).order = (a : ℤ) := order_single b.ne_zero
  obtain ⟨U,hU,hua,he⟩ := change_uniformizer (w:k⸨X⸩) hw'
    (single (a : ℤ) (b:k)) (by omega)
  refine ⟨U,hU,c,hua.trans ho,?_⟩
  rw [hx', hd, map_mul, map_zpow₀, embed_C, he]
  exact monomial_identity a m d b c hc

omit [Finite k] [CharP k 3] in
/-- The equation on the uniformizers suffices for the entire diagram. -/
theorem commutes_of_power (T U V : k⸨X⸩) (hT : 0 < T.order) (hU : 0 < U.order)
    (hV : 0 < V.order) (he : embed U hU T = V ^ a) (x : k⸨X⸩) :
    embed U hU (embed T hT x) = embed V hV (embed (param k a) (positive k a ha) x) := by
  have ho : 0 < (embed U hU T).order := by rw [embed_order]; exact mul_pos hU hT
  have hp : embed V hV (param k a) = embed U hU T := by
    rw [param, embed_single, C_one, one_mul, zpow_natCast, he]
  rw [embed_comp U T _ hU hT ho rfl, embed_comp V _ _ hV _ ho hp]

include hp in
/-- A single coordinate change normalizes the pulled-back source
monomial and gives a commuting square of Laurent embeddings. -/
theorem exists_square (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
    (m : ℕ) (hm : ¬ 3 ∣ m) (B : k⸨X⸩) (hB : ord k⸨X⸩ B = ↑(-(m:ℤ))) :
    ∃ (U V : k⸨X⸩) (hU : 0 < U.order) (hV : 0 < V.order) (c : kˣ),
      U.order = (a : ℤ) ∧ V.order = 3 ∧ embed U hU T = V ^ a ∧
      (∀ x, embed U hU (embed T hT x) =
        embed V hV (embed (param k a) (positive k a ha) x)) ∧
      V * embed U hU B = criticalB (a*m) c := by
  have ho : ord k⸨X⸩ (T * B ^ a) = ↑(3 - ((a*m : ℕ):ℤ)) := by
    rw [ord_mul, ord_pow, ord_laurent (parameter_ne_zero T hT), h3, hB,
      ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe]
    simp [sub_eq_add_neg]
  obtain ⟨U,hU,c,hu,hc⟩ := exists_critical_power a ha hp m hm (T * B^a) ho
  rw [map_mul, map_pow] at hc
  have hb : embed U hU B ≠ 0 := (map_ne_zero _).mpr
    ((ord_ne_top_iff k⸨X⸩).mp (by rw [hB]; simp))
  let V := criticalB (a*m) c / embed U hU B
  have hv : V.order = 3 := by
    have hV := div_ne_zero (criticalB_ne_zero (a*m) c) hb
    apply WithTop.coe_eq_coe.mp
    rw [← ord_laurent hV, ord_div, ord_criticalB, beta_order a U hU hu m B hB,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub]
    simp
  have hV : 0 < V.order := by omega
  have he : embed U hU T = V ^ a := by
    unfold V
    rw [div_pow, ← hc, mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]
  exact ⟨U,V,hU,hV,c,hu,hv,he,commutes_of_power a ha T U V hT hU hV he,div_mul_cancel₀ _ hb⟩

include hp in
/-- The commuting square without a prescribed source character. -/
theorem exists_commuting (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3) :
    ∃ (U V : k⸨X⸩) (hU : 0 < U.order) (hV : 0 < V.order),
      U.order = (a : ℤ) ∧ V.order = 3 ∧ embed U hU T = V ^ a ∧
      ∀ x, embed U hU (embed T hT x) =
        embed V hV (embed (param k a) (positive k a ha) x) := by
  obtain ⟨U,V,hU,hV,_,hu,hv,he,hcomm,_⟩ :=
    exists_square a ha hp T hT h3 1 (by decide) (single (-1) 1) (laurent_ord_monomial k _)
  exact ⟨U,V,hU,hV,hu,hv,he,hcomm⟩

end
end GL3LLC.Fourier.TamePower
