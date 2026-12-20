import GL3LLC.WittGhost
import GL3LLC.WittCritical
import GL3LLC.FourierAdaptedConductor

/-!
# The estimate preceding critical normalization

On quadratic exponential units the character of the Witt vector agrees
with the product of the adapted and Artin–Schreier characters. Laurent
residue duality turns this agreement into a bound on the differential.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.WittPolar

open HahnSeries Fourier

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

/-- Residue duality for a differential in Laurent coordinates. The factor
of the Laurent parameter converts ordinary residue to logarithmic residue. -/
theorem laurent_residue_dual (h : ℤ) (y : k⸨X⸩)
    (htriv : ∀ x ∈ lattice k⸨X⸩ h, (laurentPsi k).character (single 1 1 * y * x) = 1) :
    y ∈ lattice k⸨X⸩ (-h) := by
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff k⸨X⸩).mpr hy)
  have ho : ord k⸨X⸩ (single 1 1 * y) = ↑(1 + v) := by
    rw [ord_mul, laurent_ord_monomial, ← hv, WithTop.coe_add]
  have he : AddCharTrivialOnLattice k⸨X⸩ (laurentPsi k).character (1 + v + h) := by
    intro x hx
    have hn : single 1 1 * y ≠ 0 := mul_ne_zero (single_ne_zero one_ne_zero) hy
    simpa only [mul_div_cancel₀ _ hn] using
      htriv (x / (single 1 1 * y)) ((div_mem_lattice_iff _ _ _ _ h ho).mpr hx)
  have hle := ((laurentPsi k).trivialOnLattice_iff _).mp he
  rw [laurentPsi_conductor] at hle
  rw [mem_lattice, ← hv, WithTop.coe_le_coe]
  omega

/-- Realize a quadratic exponential as an actual principal unit. -/
theorem exp2_unit {r : ℕ} (hr : 0 < r) {x : k⸨X⸩} (hx : x ∈ lattice k⸨X⸩ r) :
    ∃ u : unitFiltration k⸨X⸩ r, (u.val : k⸨X⸩) = 1 + x + x^2/2 := by
  have h2 : ord k⸨X⸩ 2 = 0 := StationaryActualBetaOrder.ord_two_eq_zero_of_residue_char_three _
  have hsq : x ^ 2 / 2 ∈ lattice k⸨X⸩ r := by
    rw [div_mem_lattice_iff _ _ _ 0 _ h2, pow_two]
    exact lattice_antitone _ (by omega) (mul_mem_lattice _ hx hx)
  refine ⟨positiveUnitOfLattice _ hr ⟨_, add_mem_lattice _ hx hsq⟩, ?_⟩
  rw [coe_positiveUnitOfLattice, add_assoc]

/-- The last-coordinate formula specializes on the quadratic exponential
to the ordinary derivative with positive sign for the parameter `-β`. -/
theorem asChar_neg_exp2 (m r : ℕ) (hr : m < 3 * r)
    (β : k⸨X⸩) (hβ : ord k⸨X⸩ β = ↑(-(m : ℤ)))
    (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ r)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x + x ^ 2 / 2) :
    asChar k (-β) u = (laurentPsi k).character (single 1 1 * LaurentSeries.derivative k β * x) := by
  have hneg : ord k⸨X⸩ (-β) = ↑(-(m : ℤ)) := by rw [ord_neg, hβ]
  have hn : -β ≠ 0 := (ord_ne_top_iff _).mp (by rw [hneg]; exact WithTop.coe_ne_top)
  have hm : Fil m (last 0 (-β)) := by
    rw [fil_last_iff, ← WithTop.coe_le_coe, ← ord_laurent hn, hneg]
  rw [← character_last 0, character_exp2 _ m hm r hr x hx u hu, D_last,
    map_neg (LaurentSeries.derivative k),
    mul_neg, neg_mul, neg_neg]

/-- Comparison on the `r`-th layer. Only the bounds `r > 0` and `3r > m`
are needed to obtain the estimate at the dual differential depth. -/
theorem differential_estimate (a : Vector k n) (m r : ℕ) (ha : Fil m a) (hr : m < 3 * r)
    (b t : k⸨X⸩) (ht : t ≠ 0) (hβ : ord k⸨X⸩ (b / t) = ↑(-(m : ℤ)))
    (ξ κ : ContinuousQuasiChar k⸨X⸩) (hκ : κ ^ 2 = 1)
    (hΓ : QuasiCharTrivialOnUnitFiltration k⸨X⸩
      (ξ * asChar k (-(b / t)) * κ * (character a)⁻¹) 1)
    (had : ∀ x ∈ lattice k⸨X⸩ r, ∀ u : k⸨X⸩ˣ, (u : k⸨X⸩) = 1 + x + x ^ 2 / 2 →
      ξ u = (laurentPsi k).character (single 1 1 * (b / t * LaurentSeries.derivative k t / t) * x)) :
    D a + LaurentSeries.derivative k b / t ∈ lattice k⸨X⸩ (-(r : ℤ)) := by
  apply laurent_residue_dual
  intro x hx
  obtain ⟨u, hu⟩ := exp2_unit (show 0 < r by omega) hx
  have hu1 : u.val ∈ unitFiltration k⸨X⸩ 1 := unitFiltration_antitone _ (by omega) u.property
  have he : ξ u.val * asChar k (-(b / t)) u.val * κ u.val = character a u.val :=
    mul_inv_eq_one.mp (hΓ _ hu1)
  rw [square_tame _ (ringChar.eq _ 3) κ hκ _ hu1, mul_one, had x hx _ hu,
    asChar_neg_exp2 m r hr _ hβ x hx _ hu, character_exp2 a m ha r hr x hx _ hu,
    ← ContinuousAddChar.map_add_eq_mul] at he
  have hd : b / t * LaurentSeries.derivative k t / t + LaurentSeries.derivative k (b / t) =
      LaurentSeries.derivative k b / t := by
    rw [LaurentSupport.derivative_div _ _ ht, sub_div]
    abel
  rw [← add_mul, ← mul_add, hd] at he
  rw [mul_add, add_mul, ContinuousAddChar.map_add_eq_mul, he,
    ← ContinuousAddChar.map_add_eq_mul, add_neg_cancel, ContinuousAddChar.map_zero_eq_one]

/-- In the normalized monomial coordinates the adapted character on the
half-depth units gives the precise input to `critical_close`. -/
theorem critical_estimate (a : Vector k n) (m : ℕ) (c : kˣ) (ha : Fil m a) (hpos : 0 < m)
    (t : k⸨X⸩) (ht : ord k⸨X⸩ t = 3) (ξ κ : ContinuousQuasiChar k⸨X⸩) (hκ : κ ^ 2 = 1)
    (hΓ : QuasiCharTrivialOnUnitFiltration k⸨X⸩
      (ξ * asChar k (-(criticalB m c / t)) * κ * (character a)⁻¹) 1)
    (had : ∀ x ∈ lattice k⸨X⸩ (↑((m + 1) / 2 : ℕ)), ∀ u : k⸨X⸩ˣ,
      (u : k⸨X⸩) = 1 + x + x ^ 2 / 2 →
      ξ u = (laurentPsi k).character
        (single 1 1 * (criticalB m c / t * LaurentSeries.derivative k t / t) * x)) :
    D a + LaurentSeries.derivative k (criticalB m c) / t ∈
      lattice k⸨X⸩ (-(((m + 1) / 2 : ℕ) : ℤ)) := by
  have ht0 : t ≠ 0 := (ord_ne_top_iff _).mp (by rw [ht]; simp)
  have hβ : ord k⸨X⸩ (criticalB m c / t) = ↑(-(m : ℤ)) := by
    rw [ord_div, ord_criticalB, ht]
    change (↑(3 - (m : ℤ) - 3) : WithTop ℤ) = ↑(-(m : ℤ))
    rw [WithTop.coe_inj]
    omega
  exact differential_estimate a m ((m + 1) / 2) ha (by omega) _ t ht0 hβ ξ κ hκ hΓ had

end

end GL3LLC.WittPolar
