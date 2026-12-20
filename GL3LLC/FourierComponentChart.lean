import GL3LLC.FourierGeometricBranch
import GL3LLC.FourierBlowupChart

/-!
# Blowup coordinates for the quartic component

The source disk has integral center and radius, both reducing to zero.
In the completed blowup chart the source is the critical parameter
times a principal unit. Every prime-to-three root through one of this
unit exists uniquely on the whole chart.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Quartic

noncomputable section

/-- For every tame exponent, a principal unit has a unique root through one.
Since n² is one modulo three, the same lifting lemma works in both
congruence classes of n. -/
theorem principal_root {R : Type*} [CommRing R] [CharP R 3]
    (I : Ideal R) [HenselianRing R I] (η : R) (hη : η ∈ I)
    (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n) :
    ∃! v : R, v ^ n = 1 + η ∧ v - 1 ∈ I := by
  have hm : n * n % 3 = 1 := by
    rw [Nat.mul_mod]
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h <;> rw [h]
  let j := (n * n - 1) / 3
  have hj : 3 * j + 1 = n * n := by
    have : 0 < n * n := Nat.mul_pos hn hn
    unfold j
    omega
  obtain ⟨ρ, hρ, hs⟩ := (TameBranch.rho_henselian I j η hη).exists
  have he : (ρ ^ n) ^ n = 1 + η := by rw [← pow_mul, ← hj, hρ]
  have hu : ρ ^ n - 1 ∈ I := by
    rw [← Ideal.Quotient.eq] at hs ⊢
    rw [map_pow, hs, map_one, one_pow]
  have hi : (1 + η) ^ n - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_pow, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hη,
      add_zero, map_one, one_pow]
  refine ⟨ρ ^ n, ⟨he, hu⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  apply (TameBranch.rho_henselian I j _ hi).unique
  · exact ⟨by rw [hj, pow_mul, hy, add_sub_cancel], hy'⟩
  · exact ⟨by rw [hj, pow_mul, he, add_sub_cancel], hu⟩

namespace OnSource

variable {k : Type} [Field k] {m a : ℕ} {P : Profile k m} {c : kˣ}
  {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L] {u : L} {D : ChartData L}
  (h : OnSource P a c L u D)

def u₀ : ringOfIntegers L := ⟨u, (ord_nonneg_iff_mem_integer L _).mp h.1.le⟩
def x₀ : ringOfIntegers L := ⟨D.x, (ord_nonneg_iff_mem_integer L _).mp h.2.2.1.le⟩
def s₀ : ringOfIntegers L := ⟨D.s, (ord_nonneg_iff_mem_integer L _).mp h.2.2.2.1.le⟩

def b : ringOfIntegers L := h.u₀ * (1 + h.x₀)
def r : ringOfIntegers L := h.u₀ * h.s₀

@[simp] theorem coe_u₀ : (h.u₀ : L) = u := rfl
@[simp] theorem coe_x₀ : (h.x₀ : L) = D.x := rfl
@[simp] theorem coe_s₀ : (h.s₀ : L) = D.s := rfl
@[simp] theorem coe_b : (h.b : L) = u * (1 + D.x) := rfl
@[simp] theorem coe_r : (h.r : L) = u * D.s := rfl

theorem u₀_mem : h.u₀ ∈ IsLocalRing.maximalIdeal (ringOfIntegers L) :=
  (ord_pos_iff_mem_maximalIdeal L h.u₀).mp h.1

theorem b_mem : h.b ∈ IsLocalRing.maximalIdeal (ringOfIntegers L) :=
  Ideal.mul_mem_right _ _ h.u₀_mem

theorem r_mem : h.r ∈ IsLocalRing.maximalIdeal (ringOfIntegers L) :=
  Ideal.mul_mem_right _ _ h.u₀_mem

theorem r_ne_zero : (h.r : L) ≠ 0 := mul_ne_zero h.2.1 h.2.2.2.2.1

include h in
theorem blowup_data :
    ∃ b r : ringOfIntegers L, (b : L) = u * (1 + D.x) ∧ (r : L) = u * D.s ∧
      (r : L) ≠ 0 ∧ b ∈ IsLocalRing.maximalIdeal (ringOfIntegers L) ∧
        r ∈ IsLocalRing.maximalIdeal (ringOfIntegers L) :=
  ⟨h.b, h.r, h.coe_b, h.coe_r, h.r_ne_zero, h.b_mem, h.r_mem⟩

theorem smooth_chart : Algebra.Smooth (ringOfIntegers L) (blowupChart L h.b h.r) :=
  blowup_smooth L h.b h.r h.r_ne_zero

theorem coordinate_eq :
    coordinate L h.b h.r =
      chartC L h.u₀ * (1 + (chartC L h.x₀ + chartC L h.s₀ * chartX L)) := by
  rw [coordinate, b, r, map_mul, map_mul, map_add, map_one]
  ring

/-- The original affine variable on the completed blowup chart. -/
theorem blowup_source :
    blowupToChart L h.b h.r h.r_ne_zero
      ⟨Polynomial.X, by simpa only [Polynomial.map_X] using
        source_in_blowup L h.b h.r h.r_ne_zero Polynomial.X⟩ =
      chartC L h.u₀ * (1 + (chartC L h.x₀ + chartC L h.s₀ * chartX L)) :=
  (blowupToChart_source L h.b h.r h.r_ne_zero).trans h.coordinate_eq

/-- The affine special fiber lies over the closed source point. -/
theorem source_reduces_to_zero :
    specialFiber L (Ideal.Quotient.mk (small L) (coordinate L h.b h.r)) = 0 := by
  have hu := small_C L (a := h.u₀) h.1
  rw [h.coordinate_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ((small L).mul_mem_right _ hu),
    map_zero]

theorem coordinate_small :
    chartC L h.x₀ + chartC L h.s₀ * chartX L ∈ small L :=
  (small L).add_mem (small_C L (a := h.x₀) h.2.2.1)
    ((small L).mul_mem_right _ (small_C L (a := h.s₀) h.2.2.2.1))

theorem tame_root [CharP k 3] (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n) :
    ∃! v : Chart L,
      v ^ n = 1 + (chartC L h.x₀ + chartC L h.s₀ * chartX L) ∧ v - 1 ∈ small L := by
  haveI : CharP L 3 :=
    (RingHom.charP_iff (algebraMap k⸨X⸩ L) (algebraMap k⸨X⸩ L).injective 3).mp inferInstance
  haveI := chart_char L
  haveI := chart_henselian L
  exact principal_root (small L) _ h.coordinate_small n hn hp

end OnSource

end
end GL3LLC.Fourier.Quartic
