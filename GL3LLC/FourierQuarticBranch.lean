import GL3LLC.FourierQuarticReduction
import GL3LLC.FourierTameBranch
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# The tame branch and the Artin–Schreier translation on the entire quartic chart

The function β has a pole bounded by M. We write it as B/d with B in the
completed chart ring and d a scalar of order M. Flatness of adic completion
permits cancellation of d, so the equation with denominators cleared
determines the translation uniquely before passage to the generic fiber.
-/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.Fourier.Quartic

noncomputable section

section Chart

variable (T : Type*) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]

local notation "O" => ringOfIntegers T

theorem chart_char [CharP T 3] : CharP (Chart T) 3 := by
  haveI : CharP O 3 :=
    (RingHom.charP_iff _ (show Function.Injective (ringOfIntegers T).subtype from
      Subtype.val_injective) 3).mpr inferInstance
  exact (RingHom.charP_iff (chartC T) (by
    intro a b e
    apply Subtype.ext
    simpa only [eval_C_chart] using congrArg (chartEval T 0) e) 3).mp inferInstance

/-- Multiplication by any nonzero scalar stays injective in the completion. -/
theorem chartC_cancel {d : O} (hd : (d : T) ≠ 0) {u v : Chart T}
    (e : chartC T d * u = chartC T d * v) : u = v := by
  have hd' : C d ≠ (0 : O[X]) := by
    rw [Ne, C_eq_zero]
    exact fun h => hd (by rw [h]; rfl)
  have hr : IsSMulRegular O[X] (C d) := fun _ _ => mul_left_cancel₀ hd'
  exact (IsSMulRegular.of_flat (S := Chart T) hr) e

private theorem small_eq_map : small T = (IsLocalRing.maximalIdeal O).map (chartC T) :=
  Ideal.map_map C (algebraMap O[X] (Chart T))

theorem chartC_depth (M : ℕ) (d : O) (h : ↑(M : ℤ) ≤ ord T (d : T)) :
    chartC T d ∈ small T ^ M := by
  rw [small_eq_map, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ((LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice
    T M d).mpr ((mem_lattice T).mpr h))

theorem small_pow_eq_span (M : ℕ) (d : O) (hd : ord T (d : T) = ↑(M : ℤ)) :
    small T ^ M = Ideal.span {chartC T d} := by
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr (chartC_depth T M d hd.ge))
  have hd0 : (d : T) ≠ 0 := (ord_ne_top_iff T).mp (by rw [hd]; exact WithTop.coe_ne_top)
  have h : IsLocalRing.maximalIdeal O ^ M ≤ Ideal.span {d} := by
    intro y hy
    rw [Ideal.mem_span_singleton]
    have he := (mem_lattice T).mp
      ((LocalCorrectionCharacter.mem_maximalIdeal_pow_iff_mem_lattice T M y).mp hy)
    have hv : 0 ≤ ord T ((y : T) / d) := by
      rw [← WithTop.add_le_add_iff_right ((ord_ne_top_iff T).mpr hd0), zero_add,
        ← ord_mul, div_mul_cancel₀ _ hd0, hd]
      exact he
    refine ⟨⟨_, (ord_nonneg_iff_mem_integer T _).mp hv⟩, Subtype.ext ?_⟩
    exact (mul_div_cancel₀ (y : T) hd0).symm
  rw [small_eq_map, ← Ideal.map_pow]
  have e := Ideal.map_mono (f := chartC T) h
  rw [Ideal.map_span, Set.image_singleton] at e
  exact e

/-- The variable x = x_c + s Z over the whole completed chart. -/
def coordinate (x s : O) : Chart T := chartC T x + chartC T s * chartX T

@[simp] theorem eval_coordinate (x s z : O) :
    chartEval T z (coordinate T x s) = (x : T) + (s : T) * (z : T) := by
  simp only [coordinate, map_add, map_mul, eval_C_chart, eval_X_chart]

theorem one_add_small_unit {x : Chart T} (hx : x ∈ small T) : IsUnit (1 + x) := by
  haveI := chart_henselian T
  apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
  rw [add_sub_cancel_left]
  exact HenselianRing.jac hx

/-- The critical order gives an integral choice of all three chart depths. -/
theorem coordinate_depth (M : ℕ) (hM : 0 < M) (x s : O)
    (hx : (9 : ℕ) • ord T (x : T) = ↑(2 * (M : ℤ)))
    (hs : (4 : ℕ) • ord T (s : T) = ↑(M : ℤ)) :
    0 < 2 * M / 9 ∧ 9 * (2 * M / 9) = 2 * M ∧ coordinate T x s ∈ small T ^ (2 * M / 9) := by
  have hn : ord T (x : T) ≠ ⊤ := by
    intro h
    rw [h, show 9 = Nat.succ 8 from rfl, succ_nsmul, WithTop.add_top] at hx
    exact WithTop.top_ne_coe hx
  obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp hn
  rw [← hi, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at hx
  refine ⟨by omega, by omega, (small T ^ (2 * M / 9)).add_mem
    (chartC_depth T _ x ?_) ((small T ^ (2 * M / 9)).mul_mem_right _ (chartC_depth T _ s ?_))⟩
  · rw [← hi, WithTop.coe_le_coe]
    omega
  by_cases h : ord T (s : T) = ⊤
  · rw [h]; exact le_top
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← hj, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at hs
  rw [← hj, WithTop.coe_le_coe]
  omega

/-- The error in the source parameter for the second phase. The first phase
is the specialization at c = 0. -/
def eta (X : Chart T) (c : O) : Chart T :=
  (X ^ 3 - chartC T c * X) * Ring.inverse (1 + chartC T c * X)

@[simp] theorem eta_zero (X : Chart T) : eta T X 0 = X ^ 3 := by
  simp [eta]

theorem eta_depth (M : ℕ) (hM : 0 < M) (x s c : O)
    (hx : (9 : ℕ) • ord T (x : T) = ↑(2 * (M : ℤ)))
    (hs : (4 : ℕ) • ord T (s : T) = ↑(M : ℤ))
    (hc : ↑(M : ℤ) ≤ (2 : ℕ) • ord T (c : T)) :
    let X := coordinate T x s
    X ∈ small T ∧ IsUnit (1 + chartC T c * X) ∧
      eta T X c * (1 + chartC T c * X) = X ^ 3 - chartC T c * X ∧
      eta T X c ∈ small T ^ (2 * M / 3) ∧ 3 * (2 * M / 3) = 2 * M := by
  obtain ⟨hi, he, hd⟩ := coordinate_depth T M hM x s hx hs
  have hX : coordinate T x s ∈ small T := Ideal.pow_le_self hi.ne' hd
  have hu := one_add_small_unit T ((small T).mul_mem_left (chartC T c) hX)
  refine ⟨hX, hu, Ring.inverse_mul_cancel_right _ _ hu, ?_, by omega⟩
  have hC : chartC T c ∈ small T ^ (2 * (2 * M / 9)) := by
    apply chartC_depth
    by_cases h : ord T (c : T) = ⊤
    · rw [h]; exact le_top
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← hj, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hc
    rw [← hj, WithTop.coe_le_coe]
    omega
  apply (small T ^ (2 * M / 3)).mul_mem_right
  apply (small T ^ (2 * M / 3)).sub_mem
  · have h := Ideal.pow_mem_pow hd 3
    rw [← pow_mul, show 2 * M / 9 * 3 = 2 * M / 3 by omega] at h
    exact h
  have h := Ideal.mul_mem_mul hC hd
  rw [← pow_add, show 2 * (2 * M / 9) + 2 * M / 9 = 2 * M / 3 by omega] at h
  exact h

/-- The branch equations in the completed chart. The fraction B/d represents
β, which may have a pole even though the translation is integral. -/
structure Branch (M n : ℕ) (d : O) (B η ρ z₀ : Chart T) : Prop where
  positive : 0 < M
  denominator : ord T (d : T) = ↑(M : ℤ)
  eta_depth : η ∈ small T ^ (2 * M / 3)
  rho_eq : ρ ^ (3 * n + 1) = 1 + η
  rho_small : ρ - 1 ∈ small T
  rho_depth : ρ - 1 ∈ small T ^ (2 * M / 3)
  rho_power : ρ ^ n - 1 ∈ small T ^ (2 * M / 3)
  difference : ρ ^ (3 * n + 1) - ρ ∈ small T ^ (2 * M)
  translation : chartC T d * (z₀ ^ 3 - z₀) = B * (ρ ^ (3 * n + 1) - ρ)
  phase_depth : z₀ ^ 3 - z₀ ∈ small T ^ M
  section_depth : z₀ ∈ small T ^ M

private theorem cancel_unit {R : Type*} [CommRing R] {I : Ideal R} {x u : R}
    (hu : IsUnit u) (he : x * u ∈ I) : x ∈ I := by
  simpa only [Ring.mul_inverse_cancel_right u x hu] using I.mul_mem_right (Ring.inverse u) he

variable [CharP T 3]

/-- A single pair of sections works over the completed chart.
The order gain from the tame branch is computed in the powers of the
defining ideal before any evaluation at integral points. -/
theorem branch_of_deep_eta (M n : ℕ) (hM : 0 < M) (d : O) (hd : ord T (d : T) = ↑(M : ℤ))
    (B η : Chart T) (hη : η ∈ small T ^ (2 * M / 3)) (he : 3 * (2 * M / 3) = 2 * M) :
    ∃ ρ z₀, Branch T M n d B η ρ z₀ := by
  haveI := chart_char T
  haveI := chart_henselian T
  have hη' : η ∈ small T := Ideal.pow_le_self (by omega : 2 * M / 3 ≠ 0) hη
  obtain ⟨ρ, hr, hr'⟩ := (TameBranch.rho_henselian _ n η hη').exists
  have hρ : ρ - 1 ∈ small T ^ (2 * M / 3) := by
    apply cancel_unit (TameBranch.branch_unit _ n hr')
    rw [mul_geom_sum, hr, add_sub_cancel_left]
    exact hη
  have hρn : ρ ^ n - 1 ∈ small T ^ (2 * M / 3) := by
    rw [← mul_geom_sum]
    exact Ideal.mul_mem_right _ _ hρ
  have hp : ρ ^ (3 * n + 1) - ρ ∈ small T ^ (2 * M) := by
    rw [TameBranch.rho_identity]
    apply Ideal.mul_mem_left
    have h := Ideal.pow_mem_pow hρn 3
    rw [← pow_mul, Nat.mul_comm _ 3, he] at h
    exact h
  have hb := (small T ^ (2 * M)).mul_mem_left B hp
  rw [Nat.mul_comm 2, pow_mul, small_pow_eq_span T M d hd, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hb
  obtain ⟨r, hrb⟩ := hb
  let v := chartC T d * r
  have hv : v ∈ small T ^ M := Ideal.mul_mem_right _ _ (chartC_depth T M d hd.ge)
  obtain ⟨z, hz, hz'⟩ := (unique_small_root (Ideal.pow_le_self hM.ne' hv)).exists
  refine ⟨ρ, z, hM, hd, hη, hr, hr', hρ, hρn, hp, ?_, hz'.symm ▸ hv, ?_⟩
  · rw [hz', hrb, pow_two, mul_assoc]
  have hu : IsUnit (1 + -(z ^ 2)) :=
    one_add_small_unit T ((small T).neg_mem ((small T).pow_mem_of_mem hz 2 (by decide)))
  apply cancel_unit hu
  rw [show z * (1 + -(z ^ 2)) = -(z ^ 3 - z) by ring, hz']
  exact (small T ^ M).neg_mem hv

theorem branch_two (M n : ℕ) (hM : 0 < M) (x s c d : O)
    (hx : (9 : ℕ) • ord T (x : T) = ↑(2 * (M : ℤ)))
    (hs : (4 : ℕ) • ord T (s : T) = ↑(M : ℤ))
    (hc : ↑(M : ℤ) ≤ (2 : ℕ) • ord T (c : T))
    (hd : ord T (d : T) = ↑(M : ℤ)) (B : Chart T) :
    ∃ ρ z₀, Branch T M n d B (eta T (coordinate T x s) c) ρ z₀ := by
  obtain ⟨_, _, _, hη, he⟩ := eta_depth T M hM x s c hx hs hc
  exact branch_of_deep_eta T M n hM d hd B _ hη he

theorem branch_one (M n : ℕ) (hM : 0 < M) (x s d : O)
    (hx : (9 : ℕ) • ord T (x : T) = ↑(2 * (M : ℤ)))
    (hs : (4 : ℕ) • ord T (s : T) = ↑(M : ℤ))
    (hd : ord T (d : T) = ↑(M : ℤ)) (B : Chart T) :
    ∃ ρ z₀, Branch T M n d B (coordinate T x s ^ 3) ρ z₀ := by
  simpa only [eta_zero] using branch_two T M n hM x s 0 d hx hs (by simp [two_smul]) hd B

end Chart

namespace Branch

variable {T : Type*} [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]
  {M n : ℕ} {d : ringOfIntegers T} {B η ρ z₀ : Chart T} (h : Branch T M n d B η ρ z₀)

include h

theorem denominator_ne : (d : T) ≠ 0 :=
  (ord_ne_top_iff T).mp (by rw [h.denominator]; exact WithTop.coe_ne_top)

theorem section_small : z₀ ∈ small T := Ideal.pow_le_self h.positive.ne' h.section_depth

theorem eta_small : η ∈ small T := by
  rw [show η = ρ ^ (3 * n + 1) - 1 by rw [h.rho_eq, add_sub_cancel_left], ← mul_geom_sum]
  exact (small T).mul_mem_right _ h.rho_small

theorem geometric_unit [CharP T 3] : IsUnit (∑ j ∈ Finset.range (3 * n + 1), ρ ^ j) := by
  haveI := chart_char T
  haveI := chart_henselian T
  exact TameBranch.branch_unit _ n h.rho_small

theorem rho_unique [CharP T 3] {r : Chart T} (he : r ^ (3 * n + 1) = 1 + η)
    (hr : r - 1 ∈ small T) : r = ρ := by
  haveI := chart_char T
  haveI := chart_henselian T
  exact (TameBranch.rho_henselian _ n η h.eta_small).unique ⟨he, hr⟩ ⟨h.rho_eq, h.rho_small⟩

theorem section_unique {w : Chart T}
    (he : chartC T d * (w ^ 3 - w) = B * (ρ ^ (3 * n + 1) - ρ))
    (hw : w ∈ small T) : w = z₀ := by
  haveI := chart_henselian T
  exact (unique_small_root (Ideal.pow_le_self h.positive.ne' h.phase_depth)).unique
    ⟨hw, chartC_cancel T h.denominator_ne (he.trans h.translation.symm)⟩ ⟨h.section_small, rfl⟩

/-- Over any generic chart, the integral section solves the original
Artin–Schreier equation, with the denominator inverted. -/
theorem generic {R : Type*} [CommRing R] (f : Chart T →+* R) (hf : IsUnit (f (chartC T d)))
    {β : R} (hβ : f (chartC T d) * β = f B) :
    f z₀ ^ 3 - f z₀ = β * (f ρ ^ (3 * n + 1) - f ρ) := by
  apply hf.mul_left_cancel
  rw [← mul_assoc _ β, hβ, ← map_pow, ← map_sub, ← map_mul, h.translation,
    map_mul, map_sub, map_pow]

theorem generic_translation {R : Type*} [CommRing R] [CharP R 3]
    (f : Chart T →+* R) (hf : IsUnit (f (chartC T d))) {β : R}
    (hβ : f (chartC T d) * β = f B) (z : R) :
    (z + f z₀) ^ 3 - (z + f z₀) = β * (f ρ ^ (3 * n + 1) - 1) ↔
      z ^ 3 - z = β * (f ρ - 1) :=
  TameBranch.phase_translation n β _ _ z (h.generic f hf hβ)

theorem eval (y : ringOfIntegers T) :
    let f := chartEval T y
    f ρ ^ (3 * n + 1) = 1 + f η ∧ 0 < ord T (f ρ - 1) ∧
    f z₀ ^ 3 - f z₀ = (f B / (d : T)) * (f ρ ^ (3 * n + 1) - f ρ) ∧ 0 < ord T (f z₀) := by
  refine ⟨by rw [← map_pow, h.rho_eq, map_add, map_one], ?_, h.generic _ ?_ ?_,
    eval_small T y h.section_small⟩
  · simpa only [map_sub, map_one] using eval_small T y h.rho_small
  · rw [eval_C_chart]; exact isUnit_iff_ne_zero.mpr h.denominator_ne
  rw [eval_C_chart, mul_div_cancel₀ _ h.denominator_ne]

variable {S : Type*} [Field S] [ValuativeRel S] [TopologicalSpace S]
    [IsNonarchimedeanLocalField S] [CharP S 3] {N : ℕ} {d' : ringOfIntegers S}
    {B' η' ρ' z₀' : Chart S}

/-- Both sections are natural under maps of charts preserving the special
fiber, the parameter error and the function β. The pole bound may change. -/
theorem map (h' : Branch S N n d' B' η' ρ' z₀') (f : Chart T →+* Chart S)
    (hf : ∀ t ∈ small T, f t ∈ small S) (hη : f η = η')
    (hd : f (chartC T d) = chartC S d') (hB : f B = B') :
    f ρ = ρ' ∧ f z₀ = z₀' := by
  have hr : f ρ = ρ' := h'.rho_unique
    (by rw [← map_pow, h.rho_eq, map_add, map_one, hη])
    (by simpa only [map_sub, map_one] using hf _ h.rho_small)
  refine ⟨hr, h'.section_unique ?_ (hf _ h.section_small)⟩
  simpa only [map_mul, map_pow, map_sub, hd, hB, hr] using congrArg f h.translation

/-- For an automorphism only equality of the fractions is needed, even when
their chosen denominators differ. -/
theorem equivariant [CharP T 3] {d' : ringOfIntegers T}
    {B' η' ρ' z₀' : Chart T} (h' : Branch T M n d' B' η' ρ' z₀')
    (σ : Chart T ≃+* Chart T) (hσ : ∀ t ∈ small T, σ t ∈ small T)
    (hη : σ η = η') (hβ : σ B * chartC T d' = B' * σ (chartC T d)) :
    σ ρ = ρ' ∧ σ z₀ = z₀' := by
  have hr : σ ρ = ρ' := h'.rho_unique
    (by rw [← map_pow, h.rho_eq, map_add, map_one, hη])
    (by simpa only [map_sub, map_one] using hσ _ h.rho_small)
  refine ⟨hr, h'.section_unique ?_ (hσ _ h.section_small)⟩
  have he := congrArg σ h.translation
  simp only [map_mul, map_pow, map_sub, hr] at he
  apply σ.symm.injective
  apply chartC_cancel T h.denominator_ne
  apply σ.injective
  rw [map_mul σ, map_mul σ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  linear_combination chartC T d' * he + (ρ' ^ (3 * n + 1) - ρ') * hβ

end Branch

section Source

variable (T : Type*) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]

local notation "O" => ringOfIntegers T

/-- Express the actual source functions by identities of integral functions
on the whole chart. Here b is the value of β at the critical point,
and β on the chart is b(1+cX)/(1+X)^m. -/
def SourceBranch (M n m : ℕ) (x s b c : T) (ρ z₀ : Chart T) : Prop :=
  ∃ (x₀ s₀ d c₀ : O) (η B : Chart T),
    (x₀ : T) = x ∧ (s₀ : T) = s ∧ (d : T) = b⁻¹ ∧ (c₀ : T) = c ∧
    let X := coordinate T x₀ s₀
    IsUnit (1 + X) ∧ IsUnit (1 + chartC T c₀ * X) ∧
    η * (1 + chartC T c₀ * X) = X ^ 3 - chartC T c₀ * X ∧
    B * (1 + X) ^ m = 1 + chartC T c₀ * X ∧
    Branch T M n d B η ρ z₀

theorem source_branch [CharP T 3] (M n m : ℕ) (hM : 0 < M) (x s b c : T)
    (hx : (9 : ℕ) • ord T x = ↑(2 * (M : ℤ)))
    (hs : (4 : ℕ) • ord T s = ↑(M : ℤ)) (hb : ord T b = ↑(-(M : ℤ)))
    (hc : ↑(M : ℤ) ≤ (2 : ℕ) • ord T c) :
    ∃ ρ z₀, SourceBranch T M n m x s b c ρ z₀ := by
  have hd : ord T b⁻¹ = ↑(M : ℤ) := by
    have hb0 : b ≠ 0 := (ord_ne_top_iff T).mp (by rw [hb]; exact WithTop.coe_ne_top)
    apply WithTop.add_right_cancel ((ord_ne_top_iff T).mpr hb0)
    rw [← ord_mul, inv_mul_cancel₀ hb0, ord_one, hb, ← WithTop.coe_add, add_neg_cancel,
      WithTop.coe_zero]
  let d : O := ⟨b⁻¹, (ord_nonneg_iff_mem_integer T _).mp (by rw [hd]; simp)⟩
  let x₀ : O := ⟨x, (ord_nonneg_iff_mem_integer T _).mp (disk_positive M hM x hx.ge).le⟩
  let s₀ : O := ⟨s, (ord_nonneg_iff_mem_integer T _).mp
    ((nsmul_nonneg_iff (by decide : (4 : ℕ) ≠ 0)).mp (by rw [hs]; simp))⟩
  let c₀ : O := ⟨c, (ord_nonneg_iff_mem_integer T _).mp
    ((nsmul_nonneg_iff (by decide : (2 : ℕ) ≠ 0)).mp (le_trans (by simp) hc))⟩
  let X := coordinate T x₀ s₀
  let B := (1 + chartC T c₀ * X) * Ring.inverse ((1 + X) ^ m)
  obtain ⟨hX, hu, he, _, _⟩ := eta_depth T M hM x₀ s₀ c₀ hx hs hc
  have hv := one_add_small_unit T hX
  obtain ⟨ρ, z₀, h⟩ := branch_two T M n hM x₀ s₀ c₀ d hx hs hc hd B
  exact ⟨ρ, z₀, x₀, s₀, d, c₀, _, B, rfl, rfl, rfl, rfl, hv, hu, he,
    Ring.inverse_mul_cancel_right _ _ (hv.pow m), h⟩

end Source

namespace Reduction

variable {T : Type*} [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [CharP T 3]
    {M : ℕ} {x s : T} {r w : Chart T}

theorem tame_one {β : T}
    (h : Reduction T M (-β) β 0 0 β β (fun y => -β / (1 + y) + β * (1 + y) ^ 2) x s r w)
    (n : ℕ) (hM : 0 < M) (hβ : ord T β = ↑(-(M : ℤ))) :
    ∃ ρ z₀, SourceBranch T M n 1 x s β 0 ρ z₀ :=
  source_branch T M n 1 hM x s β 0 h.center_val h.scale_val hβ (by simp [two_smul])

theorem tame_two {a c : T}
    (h : Reduction T M (-a + c) (-(a + c)) c (-c) (-c) (-(-a + c))
      (fun y => a / (1 + y) ^ 2 + c / (1 + y) + (-a + c) * (1 + y)) x s r w)
    (n : ℕ) (hM : 0 < M) (ha : ord T a = ↑(-(M : ℤ)))
    (hc : ↑(-(M : ℤ)) ≤ (2 : ℕ) • ord T c) :
    ∃ ρ z₀, SourceBranch T M n 2 x s (-a + c) (c / (-a + c)) ρ z₀ := by
  have hb := (coefficients_two M hM a c ha hc).1
  apply source_branch T M n 2 hM x s _ _ h.center_val h.scale_val hb
  have hb0 : -a + c ≠ 0 := (ord_ne_top_iff T).mp (by rw [hb]; exact WithTop.coe_ne_top)
  rw [← WithTop.add_le_add_iff_right (show 2 • ord T (-a + c) ≠ ⊤ by
    rw [hb, ← WithTop.coe_nsmul]; exact WithTop.coe_ne_top), ← smul_add, ← ord_mul,
    div_mul_cancel₀ _ hb0, hb, ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_eq_mul]
  rw [show (M : ℤ) + ((2 : ℕ) : ℤ) * (-(M : ℤ)) = -(M : ℤ) by omega]
  exact hc

end Reduction

namespace SourceBranch

variable {T : Type*} [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] {M n m : ℕ} {x s b c : T} {ρ z₀ : Chart T}
    (h : SourceBranch T M n m x s b c ρ z₀)

include h

/-- Evaluation recovers both original rational functions on every integral
section of the formal chart. -/
theorem eval (y : ringOfIntegers T) :
    let X := x + s * (y : T)
    let f := chartEval T y
    1 + X ≠ 0 ∧ 1 + c * X ≠ 0 ∧
      f ρ ^ (3 * n + 1) = 1 + (X ^ 3 - c * X) / (1 + c * X) ∧
      0 < ord T (f ρ - 1) ∧
      f z₀ ^ 3 - f z₀ = b * (1 + c * X) / (1 + X) ^ m * (f ρ ^ (3 * n + 1) - f ρ) ∧
      0 < ord T (f z₀) := by
  obtain ⟨x₀, s₀, d, c₀, η, B, hx, hs, hd, hc, hu, hv, he, hb, h'⟩ := h
  obtain ⟨hr, hr', hz, hz'⟩ := h'.eval y
  have hu' := (hu.map (chartEval T y)).ne_zero
  have hv' := (hv.map (chartEval T y)).ne_zero
  have he' := congrArg (chartEval T y) he
  have hb' := congrArg (chartEval T y) hb
  simp only [map_mul, map_add, map_sub, map_one, map_pow, eval_coordinate, eval_C_chart,
    hx, hs, hc] at hu' hv' he' hb'
  refine ⟨hu', hv', ?_, hr', ?_, hz'⟩
  · rw [hr, (eq_div_iff hv').mpr he']
  rw [hz, hd, (eq_div_iff (pow_ne_zero m hu')).mpr hb', div_inv_eq_mul]
  ring

theorem translation [CharP T 3] (y : ringOfIntegers T) (z : T) :
    let X := x + s * (y : T)
    let β := b * (1 + c * X) / (1 + X) ^ m
    let f := chartEval T y
    (z + f z₀) ^ 3 - (z + f z₀) = β * (f ρ ^ (3 * n + 1) - 1) ↔
      z ^ 3 - z = β * (f ρ - 1) :=
  TameBranch.phase_translation n _ _ _ _ (h.eval y).2.2.2.2.1

/-- On transporting the parameter and the coefficients the error η and
numerator B are forced by their equations. Thus both chosen sections
commute with coefficient changes and, in particular, conjugation. -/
theorem map {S : Type*} [Field S] [ValuativeRel S] [TopologicalSpace S]
    [IsNonarchimedeanLocalField S] [CharP S 3] {N : ℕ} {ρ' z₀' : Chart S}
    (σ : T →+* S) (f : Chart T →+* Chart S)
    (hf : ∀ t ∈ small T, f t ∈ small S)
    (hC : ∀ t : ringOfIntegers T, ∀ v : ringOfIntegers S, σ t = v →
      f (chartC T t) = chartC S v)
    (hZ : f (chartX T) = chartX S)
    (h' : SourceBranch S N n m (σ x) (σ s) (σ b) (σ c) ρ' z₀') :
    f ρ = ρ' ∧ f z₀ = z₀' := by
  obtain ⟨x₀, s₀, d, c₀, η, B, hx, hs, hd, hc, _, _, he, hb, h₀⟩ := h
  obtain ⟨x₁, s₁, d', c₁, η', B', hx', hs', hd', hc', hu, hv, he', hb', h₁⟩ := h'
  have hX : f (coordinate T x₀ s₀) = coordinate S x₁ s₁ := by
    rw [coordinate, map_add, map_mul, hZ,
      hC x₀ x₁ (by rw [hx, hx']), hC s₀ s₁ (by rw [hs, hs']), coordinate]
  have hC' := hC c₀ c₁ (by rw [hc, hc'])
  apply h₀.map h₁ f hf _ (hC d d' (by rw [hd, hd', map_inv₀]))
  · apply (hu.pow m).mul_right_cancel
    rw [hb']
    simpa only [map_mul, map_add, map_one, map_pow, hX, hC'] using congrArg f hb
  apply hv.mul_right_cancel
  rw [he']
  simpa only [map_mul, map_add, map_one, map_pow, map_sub, hX, hC'] using congrArg f he

theorem unique [CharP T 3] {ρ' z₀' : Chart T}
    (h' : SourceBranch T M n m x s b c ρ' z₀') : ρ = ρ' ∧ z₀ = z₀' := by
  refine h.map (RingHom.id _) (RingHom.id _) (fun _ ht => ht) ?_ rfl h'
  intro t v hv
  exact congrArg (chartC T) (Subtype.ext hv)

end SourceBranch

section Transport

/-- A map of the integer rings acts coefficientwise on all finite
quotients of the restricted chart. -/
private theorem lift_chart_map (T S : Type*) [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Field S] [ValuativeRel S] [TopologicalSpace S]
    [IsNonarchimedeanLocalField S] (g : ringOfIntegers T →+* ringOfIntegers S)
    [IsLocalHom g] :
    ∃ f : Chart T →+* Chart S, (∀ t ∈ small T, f t ∈ small S) ∧
      (∀ a, f (chartC T a) = chartC S (g a)) ∧ f (chartX T) = chartX S ∧
      ∀ n x p, AdicCompletion.evalₐ (chartIdeal T) n x = Ideal.Quotient.mk _ p →
        AdicCompletion.evalₐ (chartIdeal S) n (f x) = Ideal.Quotient.mk _ (p.map g) := by
  let I := chartIdeal T
  let J := chartIdeal S
  let G := Polynomial.mapRingHom g
  have hg : I.map G ≤ J := by
    have h : (IsLocalRing.maximalIdeal _).map g ≤ IsLocalRing.maximalIdeal _ :=
      Ideal.map_le_iff_le_comap.mpr (IsLocalRing.maximalIdeal_comap g).ge
    have e : G.comp C = C.comp g := RingHom.ext fun _ => Polynomial.map_C g
    rw [show I = (IsLocalRing.maximalIdeal _).map C from rfl, Ideal.map_map, e,
      ← Ideal.map_map]
    exact Ideal.map_mono h
  have hpow (n : ℕ) : I ^ n ≤ Ideal.comap G (J ^ n) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hg n
  let ψ (n : ℕ) := Ideal.Quotient.lift (I ^ n) ((Ideal.Quotient.mk (J ^ n)).comp G)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hpow n ha))
  let F (n : ℕ) := (ψ n).comp (AdicCompletion.evalₐ I n).toRingHom
  have compat {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorPow J h).comp (F n) = F m := by
    apply RingHom.ext
    intro t
    induction t using AdicCompletion.induction_on with
    | h a =>
      simp only [RingHom.comp_apply, F, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AdicCompletion.evalₐ_mk]
      change Ideal.Quotient.mk (J ^ m) (G (a.val n)) = Ideal.Quotient.mk _ (G (a.val m))
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
      apply hpow
      simpa using SModEq.sub_mem.mp (a.property h).symm
  let f := AdicCompletion.liftRingHom J F compat
  have he : f.comp (algebraMap (ringOfIntegers T)[X] (Chart T)) =
      (algebraMap (ringOfIntegers S)[X] (Chart S)).comp G := by
    apply RingHom.ext
    intro a
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ J n (f (AdicCompletion.of I _ a)) =
      AdicCompletion.evalₐ J n (AdicCompletion.of J _ (G a))
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_of]
    change ψ n (AdicCompletion.evalₐ I n (AdicCompletion.of I _ a)) = _
    rw [AdicCompletion.evalₐ_of]
    rfl
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · change small T ≤ Ideal.comap f (small S)
    rw [← Ideal.map_le_iff_le_comap, small, Ideal.map_map, he, ← Ideal.map_map]
    exact Ideal.map_mono hg
  · intro a
    have h := DFunLike.congr_fun he (C a)
    rw [RingHom.comp_apply, RingHom.comp_apply, show G (C a) = C (g a) from Polynomial.map_C g] at h
    exact h
  · have h := DFunLike.congr_fun he X
    rw [RingHom.comp_apply, RingHom.comp_apply, show G X = X from Polynomial.map_X g] at h
    exact h
  intro n x p hp
  change AdicCompletion.evalₐ J n (AdicCompletion.liftRingHom J F compat x) = _
  rw [AdicCompletion.evalₐ_liftRingHom]
  change ψ n (AdicCompletion.evalₐ I n x) = _
  rw [hp]
  rfl

variable (L T : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Algebra L T] [ValuativeExtension L T] [CharP T 3]

/-- A coefficient extension acts simultaneously on the two distinguished
sections for all source charts. -/
theorem chart_extension :
    ∃ f : Chart L →+* Chart T,
      (∀ t ∈ small L, f t ∈ small T) ∧
      (∀ a, f (chartC L a) = chartC T (algebraMap (ringOfIntegers L) (ringOfIntegers T) a)) ∧
      f (chartX L) = chartX T ∧
      ∀ {M N n m : ℕ} {x s b c : L} {ρ z : Chart L} {ρ' z' : Chart T},
        SourceBranch L M n m x s b c ρ z →
        SourceBranch T N n m (algebraMap L T x) (algebraMap L T s) (algebraMap L T b)
          (algebraMap L T c) ρ' z' → f ρ = ρ' ∧ f z = z' := by
  obtain ⟨f, hf, hC, hZ, _⟩ :=
    lift_chart_map L T (algebraMap (ringOfIntegers L) (ringOfIntegers T))
  refine ⟨f, hf, hC, hZ, ?_⟩
  intro M N n m x s b c ρ z ρ' z' h h'
  refine h.map (algebraMap L T) f hf ?_ hZ h'
  intro t v hv
  rw [hC, show algebraMap (ringOfIntegers L) (ringOfIntegers T) t = v from Subtype.ext hv]

variable [Module.Finite L T]

/-- The coefficient action of any field automorphism lifts to an automorphism
of the entire chart and carries each branch and translation to its conjugate. -/
theorem chart_conjugation (σ : Gal(T/L)) :
    ∃ f : Chart T ≃+* Chart T, (∀ t ∈ small T, f t ∈ small T) ∧
      (∀ a, f (chartC T a) = chartC T (galoisIntegerEquiv L T σ a)) ∧
      f (chartX T) = chartX T ∧
      ∀ {M n m : ℕ} {x s b c : T} {ρ z ρ' z' : Chart T},
        SourceBranch T M n m x s b c ρ z →
        SourceBranch T M n m (σ x) (σ s) (σ b) (σ c) ρ' z' → f ρ = ρ' ∧ f z = z' := by
  let g := galoisIntegerEquiv L T σ
  haveI : IsLocalHom g.toRingHom := ⟨fun a ha => by
    have h : IsUnit (g.symm (g a)) := ha.map g.symm
    rwa [g.symm_apply_apply] at h⟩
  haveI : IsLocalHom g.symm.toRingHom := ⟨fun a ha => by
    have h : IsUnit (g (g.symm a)) := ha.map g
    rwa [g.apply_symm_apply] at h⟩
  obtain ⟨f, hf, hC, hZ, ef⟩ := lift_chart_map T T g.toRingHom
  obtain ⟨f', _, _, _, ef'⟩ := lift_chart_map T T g.symm.toRingHom
  have hi : f.comp f' = RingHom.id _ := by
    apply RingHom.ext
    intro t
    apply AdicCompletion.ext_evalₐ
    intro n
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (chartIdeal T) n t)
    have he := ef n _ _ (ef' n t p hp.symm)
    rw [Polynomial.map_map, show g.toRingHom.comp g.symm.toRingHom = RingHom.id _ from
      RingHom.ext fun a => g.apply_symm_apply a, Polynomial.map_id, hp] at he
    exact he
  have hj : f'.comp f = RingHom.id _ := by
    apply RingHom.ext
    intro t
    apply AdicCompletion.ext_evalₐ
    intro n
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (chartIdeal T) n t)
    have he := ef' n _ _ (ef n t p hp.symm)
    rw [Polynomial.map_map, show g.symm.toRingHom.comp g.toRingHom = RingHom.id _ from
      RingHom.ext fun a => g.symm_apply_apply a, Polynomial.map_id, hp] at he
    exact he
  refine ⟨RingEquiv.ofRingHom f f' hi hj, hf, hC, hZ, ?_⟩
  intro M n m x s b c ρ z ρ' z' h h'
  refine h.map σ.toRingEquiv.toRingHom f hf ?_ hZ h'
  intro t v hv
  rw [hC, show g.toRingHom t = v from Subtype.ext hv]

end Transport

end

end GL3LLC.Fourier.Quartic
