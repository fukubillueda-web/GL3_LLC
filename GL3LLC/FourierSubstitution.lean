import GL3LLC.LaurentEmbedding
import GL3LLC.LaurentWittLift

/-! Substitution in a Laurent series with a parameter varying over the affine line. -/

open scoped LaurentSeries PowerSeries Polynomial

namespace GL3LLC.Fourier

open HahnSeries LaurentEmbedding

noncomputable section

variable {k K : Type} [Field k] [Field K]

variable {R : Type} [CommRing R]

private theorem unit_of_leading (T : R⸨X⸩) (hu : IsUnit (T.coeff T.order)) : IsUnit T := by
  have hp : IsUnit T.powerSeriesPart := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
    exact hu
  have hm : IsUnit (single T.order (1 : R)) :=
    isUnit_iff_exists_inv.mpr ⟨single (-T.order) 1, by simp⟩
  simpa only [LaurentSeries.single_order_mul_powerSeriesPart] using
    hm.mul (hp.map (ofPowerSeries ℤ R))

private theorem map_zpow_unit (y : R →+* K) (u : R⸨X⸩ˣ) (d : ℤ) :
    WittLift.map y ((u ^ d : R⸨X⸩ˣ) : R⸨X⸩) = WittLift.map y u ^ d := by
  change ((Units.map (WittLift.map y).toMonoidHom (u ^ d) : K⸨X⸩ˣ) : K⸨X⸩) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem map_power (y : R →+* K) (p : R⟦X⟧) :
    WittLift.map y (p : R⸨X⸩) = (PowerSeries.map y p : K⸨X⸩) := by
  ext i
  rw [WittLift.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · exact map_zero y
  · exact (PowerSeries.coeff_map y _ p).symm

private theorem map_single_one (y : k →+* K) (j : ℤ) :
    WittLift.map y (single j 1) = single j 1 := by
  ext i
  rw [WittLift.map_coeff, coeff_single, coeff_single]
  split <;> simp

variable [IsDomain R]

/-- A Laurent series over a domain is a unit precisely when its leading
coefficient is a unit. -/
theorem isUnit_iff_coeff_order (G : R⸨X⸩) : IsUnit G ↔ IsUnit (G.coeff G.order) := by
  refine ⟨fun h => ?_, unit_of_leading G⟩
  obtain ⟨H, he⟩ := isUnit_iff_exists_inv.mp h
  rw [← leadingCoeff_eq]
  exact isUnit_iff_exists_inv.mpr
    ⟨H.leadingCoeff, by rw [← leadingCoeff_mul, he, leadingCoeff_one]⟩

/-- Adding a term of strictly higher order preserves both the unit
property and the order of the family. -/
theorem unit_add_of_order_lt {G H : R⸨X⸩} (hu : IsUnit G) (ho : G.order < H.order) :
    IsUnit (G + H) ∧ (G + H).order = G.order := by
  have hc : IsUnit ((G + H).coeff G.order) := by
    rw [coeff_add, coeff_eq_zero_of_lt_order ho, add_zero]
    exact (isUnit_iff_coeff_order G).mp hu
  have he : (G + H).order = G.order := by
    refine le_antisymm (order_le_of_coeff_ne_zero hc.ne_zero) ?_
    by_contra! h
    have hz : G + H = 0 := coeff_order_eq_zero.mp (by
      rw [coeff_add, coeff_eq_zero_of_lt_order h, coeff_eq_zero_of_lt_order (h.trans ho),
        add_zero])
    exact hc.ne_zero (by rw [hz, coeff_zero])
  exact ⟨unit_of_leading _ (by rwa [he]), he⟩

private theorem order_unit_zpow (u : R⸨X⸩ˣ) (d : ℤ) :
    ((u ^ d : R⸨X⸩ˣ) : R⸨X⸩).order = (u : R⸨X⸩).order * d := by
  cases d with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, order_pow,
      nsmul_eq_mul, mul_comm]
  | negSucc n =>
    have hh := order_mul (u ^ (n + 1) : R⸨X⸩ˣ).ne_zero
      ((u ^ (n + 1) : R⸨X⸩ˣ)⁻¹).ne_zero
    rw [Units.mul_inv, order_one, Units.val_pow_eq_pow_val, order_pow, nsmul_eq_mul] at hh
    rw [zpow_negSucc, Int.negSucc_eq, mul_neg, mul_comm (u : R⸨X⸩).order, ← Nat.cast_succ]
    exact neg_eq_of_add_eq_zero_right hh.symm |>.symm

private theorem order_power_unit (p : R⟦X⟧) (hp : IsUnit p) :
    (p : R⸨X⸩).order = 0 := by
  have hc := (PowerSeries.isUnit_iff_constantCoeff.mp hp).ne_zero
  apply le_antisymm
  · apply order_le_of_coeff_ne_zero
    simpa only [PowerSeries.coeff_coe, if_neg (lt_irrefl _), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  by_contra! h
  have hz := coeff_order_eq_zero.mp
    (show (p : R⸨X⸩).coeff (p : R⸨X⸩).order = 0 by rw [PowerSeries.coeff_coe, if_pos h])
  exact (hp.map (ofPowerSeries ℤ R)).ne_zero hz

/-- Laurent substitution over a domain with a parameter of positive order and
invertible leading coefficient, compatible with all field specializations. -/
theorem exists_substitution_of_domain (i : k →+* R) (T : R⸨X⸩) (hT : 0 < T.order)
    (hu : IsUnit (T.coeff T.order)) (g : k⸨X⸩) (hg : g ≠ 0) :
    ∃ G : R⸨X⸩, IsUnit G ∧ G.order = T.order * g.order ∧
      ∀ (K : Type) [Field K] (y : R →+* K) (hy : 0 < (WittLift.map y T).order),
        WittLift.map y G =
          embed (WittLift.map y T) hy (WittLift.map (y.comp i) g) := by
  let u := (unit_of_leading T hu).unit
  have he : (u : R⸨X⸩) = T := (unit_of_leading T hu).unit_spec
  let t : R⟦X⟧ := PowerSeries.mk fun n => T.coeff (n : ℤ)
  have ht : PowerSeries.HasSubst t := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    unfold t
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Nat.cast_zero]
    exact coeff_eq_zero_of_lt_order hT
  let p : R⟦X⟧ := PowerSeries.subst t (PowerSeries.map i g.powerSeriesPart)
  have hp : IsUnit p := by
    have hg' : IsUnit g.powerSeriesPart := by
      rw [PowerSeries.isUnit_iff_constantCoeff,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, isUnit_iff_ne_zero]
      exact mt coeff_order_eq_zero.mp hg
    unfold p
    rw [← PowerSeries.coe_substAlgHom ht]
    exact (hg'.map (PowerSeries.map i)).map (PowerSeries.substAlgHom (R := R) ht)
  refine ⟨((u ^ g.order : R⸨X⸩ˣ) : R⸨X⸩) * (p : R⸨X⸩),
    (u ^ g.order : R⸨X⸩ˣ).isUnit.mul (hp.map (ofPowerSeries ℤ R)), ?_, ?_⟩
  · rw [order_mul (u ^ g.order : R⸨X⸩ˣ).ne_zero (hp.map (ofPowerSeries ℤ R)).ne_zero,
      order_unit_zpow, he, order_power_unit p hp, add_zero]
  intro K _ y hy
  have ht' : PowerSeries.map y t = LaurentSupport.nonnegativePart (WittLift.map y T) := by
    ext n
    rw [PowerSeries.coeff_map, LaurentSupport.coeff_nonnegativePart, WittLift.map_coeff]
    exact congrArg y (PowerSeries.coeff_mk n _)
  have hg' : PowerSeries.map y (PowerSeries.map i g.powerSeriesPart) =
      PowerSeries.map (y.comp i) g.powerSeriesPart := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, RingHom.comp_apply]
  have hp' : PowerSeries.map y p =
      PowerSeries.subst (LaurentSupport.nonnegativePart (WittLift.map y T))
        (PowerSeries.map (y.comp i) g.powerSeriesPart) := by
    rw [← ht', ← hg']
    exact PowerSeries.map_subst ht _
  conv_rhs => rw [← g.single_order_mul_powerSeriesPart]
  rw [map_mul, map_zpow_unit, he, map_power, hp', map_mul, map_single_one,
    map_power, map_mul, embed_single, C_one, one_mul, embed_powerSeries]

/-- Polynomial families of cubic parameters admit Laurent substitution before
specialization at every finite residue extension. -/
theorem exists_substitution (T : k[X]⸨X⸩) (hT : T.order = 3) (hu : IsUnit (T.coeff 3))
    (g : k⸨X⸩) (hg : g ≠ 0) :
    ∃ G : k[X]⸨X⸩, IsUnit G ∧ G.order = 3 * g.order ∧
      ∀ (K : Type) [Field K] [Finite K] (y : k[X] →+* K)
        (hy : 0 < (WittLift.map y T).order), WittLift.map y G =
          embed (WittLift.map y T) hy (WittLift.map (y.comp Polynomial.C) g) := by
  obtain ⟨G, hG, ho, he⟩ := exists_substitution_of_domain Polynomial.C T
    (by omega) (by rwa [hT]) g hg
  rw [hT] at ho
  exact ⟨G, hG, ho, fun K _ _ => he K⟩

end

end GL3LLC.Fourier
