import GL3LLC.FourierQuarticCenter
import GL3LLC.FourierQuarticPhase
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian

/-! The quartic Fourier component over the completed affine chart. -/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.Fourier.Quartic

noncomputable section

section Formal

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem one_add_unit {I : Ideal R} [HenselianRing R I] {x : R} (hx : x ∈ I) :
    IsUnit (1 + x) := by
  apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
  rw [add_sub_cancel_left]
  exact HenselianRing.jac hx

/-- The Artin–Schreier equation has a unique small solution over a
Henselian pair. -/
theorem unique_small_root {I : Ideal R} [HenselianRing R I] {r : R} (hr : r ∈ I) :
    ∃! w : R, w ∈ I ∧ w ^ 3 - w = r := by
  let p : R[X] := X ^ 3 - (X + C r)
  have hm : p.Monic := by
    nontriviality R
    apply (monic_X_pow 3).sub_of_left
    rw [degree_X_add_C, degree_X_pow]
    decide
  have h0 : p.eval 0 ∈ I := by simpa [p] using I.neg_mem hr
  have hd : IsUnit (Ideal.Quotient.mk I (p.derivative.eval 0)) := by
    simp [p]
  obtain ⟨w, hw, hw'⟩ := HenselianRing.is_henselian p hm 0 h0 hd
  rw [sub_zero] at hw'
  have he : w ^ 3 - w = r := by
    rw [IsRoot.def] at hw
    simp only [p, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hw
    linear_combination hw
  refine ⟨w, ⟨hw', he⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  have hu : IsUnit (1 + -(t ^ 2 + t * w + w ^ 2)) :=
    one_add_unit (I.neg_mem (I.add_mem (I.add_mem (I.pow_mem_of_mem ht 2 (by decide))
      (I.mul_mem_left _ hw')) (I.pow_mem_of_mem hw' 2 (by decide))))
  apply hu.mul_left_cancel
  linear_combination he - ht'

/-- Extend evaluation from a polynomial ring by passing to all finite
quotients of the complete target. -/
private theorem extend_adic (I : Ideal R) (J : Ideal S) [IsAdicComplete J S]
    (f : R →+* S) (hf : I.map f ≤ J) :
    ∃ e : AdicCompletion I R →+* S,
      (∀ a, e (algebraMap R (AdicCompletion I R) a) = f a) ∧
      ∀ x ∈ I.map (algebraMap R (AdicCompletion I R)), e x ∈ J := by
  have hpow (n : ℕ) : I ^ n ≤ Ideal.comap f (J ^ n) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hf n
  let g (n : ℕ) : R ⧸ I ^ n →+* S ⧸ J ^ n :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk (J ^ n)).comp f)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hpow n ha))
  let F (n : ℕ) := (g n).comp (AdicCompletion.evalₐ I n).toRingHom
  have compat {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorPow J h).comp (F n) = F m := by
    apply RingHom.ext
    intro t
    induction t using AdicCompletion.induction_on with
    | h a =>
      simp only [RingHom.comp_apply, F, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AdicCompletion.evalₐ_mk]
      change Ideal.Quotient.mk (J ^ m) (f (a.val n)) = Ideal.Quotient.mk _ (f (a.val m))
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
      apply hpow
      have ha := SModEq.sub_mem.mp (a.property h).symm
      simpa using ha
  let e := IsAdicComplete.liftRingHom J F compat
  have he : e.comp (algebraMap R (AdicCompletion I R)) = f := by
    apply DFunLike.coe_injective
    apply IsHausdorff.funext' J
    intro n a
    rw [RingHom.comp_apply]
    unfold e
    rw [IsAdicComplete.mk_liftRingHom]
    change g n (AdicCompletion.evalₐ I n (AdicCompletion.of I R a)) = _
    rw [AdicCompletion.evalₐ_of]
    rfl
  refine ⟨e, DFunLike.congr_fun he, ?_⟩
  change I.map _ ≤ Ideal.comap e J
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, he]
  exact hf

end Formal

section Chart

variable (T : Type*) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]

local notation "O" => ringOfIntegers T
local notation "m" => IsLocalRing.maximalIdeal O

/-- The defining ideal for the completion along the special fiber. -/
def chartIdeal : Ideal O[X] := (m).map Polynomial.C

/-- The restricted chart ring, the completion of the affine line along
the maximal ideal of the coefficient ring. -/
abbrev Chart := AdicCompletion (chartIdeal T) O[X]

def small : Ideal (Chart T) := (chartIdeal T).map (algebraMap O[X] (Chart T))

theorem chart_henselian : HenselianRing (Chart T) (small T) := by
  haveI : IsAdicComplete (small T) (Chart T) :=
    (IsAdicComplete.map_algebraMap_iff (chartIdeal T) (Chart T)).mpr
      (AdicCompletion.isAdicComplete (Ideal.fg_of_isNoetherianRing _))
  infer_instance

private theorem integral_henselian : HenselianRing O m := by
  letI : UniformSpace T := IsTopologicalAddGroup.rightUniformSpace T
  letI : IsUniformAddGroup T := isUniformAddGroup_of_addCommGroup
  infer_instance

private theorem exists_evaluation (z : O) :
    ∃ e : Chart T →+* O,
      (∀ a, e (algebraMap O[X] (Chart T) a) = eval z a) ∧
      ∀ x ∈ small T, e x ∈ m := by
  letI : UniformSpace T := IsTopologicalAddGroup.rightUniformSpace T
  letI : IsUniformAddGroup T := isUniformAddGroup_of_addCommGroup
  apply extend_adic (chartIdeal T) m (evalRingHom z)
  rw [chartIdeal, Ideal.map_map, show (evalRingHom z).comp C = RingHom.id O by
    apply RingHom.ext
    intro a
    change eval z (C a) = a
    rw [eval_C], Ideal.map_id]

/-- Evaluation of a restricted series at an integral parameter. -/
def chartEval (z : O) : Chart T →+* T :=
  (ringOfIntegers T).subtype.comp (exists_evaluation T z).choose

theorem eval_map (z : O) (p : O[X]) :
    chartEval T z (algebraMap O[X] (Chart T) p) = ((eval z p : O) : T) :=
  congrArg (fun a : O => (a : T)) ((exists_evaluation T z).choose_spec.1 p)

theorem eval_small (z : O) {r : Chart T} (hr : r ∈ small T) :
    0 < ord T (chartEval T z r) :=
  (ord_pos_iff_mem_maximalIdeal T _).mpr ((exists_evaluation T z).choose_spec.2 r hr)

def chartC : O →+* Chart T := (algebraMap O[X] (Chart T)).comp C

def chartX : Chart T := algebraMap O[X] (Chart T) X

@[simp] theorem eval_C_chart (z a : O) : chartEval T z (chartC T a) = (a : T) := by
  rw [chartC, RingHom.comp_apply, eval_map, eval_C]

@[simp] theorem eval_X_chart (z : O) : chartEval T z (chartX T) = (z : T) := by
  rw [chartX, eval_map, eval_X]

theorem small_C {a : O} (ha : 0 < ord T (a : T)) : chartC T a ∈ small T :=
  Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem C ((ord_pos_iff_mem_maximalIdeal T a).mp ha))

/-- The common form of the rational remainders of both phases. -/
def remainder {K : Type*} [Field K] (μ ν x : K) : K :=
  x ^ 5 * (μ + ν * x) / (1 + x) ^ 2

/-- Write the variable as x times the integral factor 1+(s/x)Z. Both
coefficients of the resulting numerator have strictly positive order.
The equation is an identity in the completed polynomial ring. -/
def IsRemainder (x s μ ν : T) (r : Chart T) : Prop :=
  ∃ a d b c : O, (a : T) = x ∧ (d : T) = s / x ∧
    (b : T) = x ^ 5 * μ ∧ (c : T) = x ^ 5 * ν ∧
    let U := 1 + chartC T d * chartX T
    let Y := chartC T a * U
    IsUnit (1 + Y) ∧ r * (1 + Y) ^ 2 = U ^ 5 * (chartC T b + chartC T c * Y)

theorem eval_remainder {x s μ ν : T} {r : Chart T} (hr : IsRemainder T x s μ ν r)
    (hx : x ≠ 0) (z : O) :
    chartEval T z r = remainder μ ν (x + s * z) := by
  obtain ⟨a, d, b, c, ha, hd, hb, hc, hu, he⟩ := hr
  let U := 1 + (s / x) * (z : T)
  have hU : x * U = x + s * z := by
    unfold U
    field_simp
  have hf := congrArg (chartEval T z) he
  have hn := (hu.map (chartEval T z)).ne_zero
  simp only [map_one, map_mul, map_add, map_pow, eval_C_chart, eval_X_chart,
    ha, hd, hb, hc] at hf hn
  rw [remainder, ← hU, eq_div_iff (pow_ne_zero _ hn)]
  exact hf.trans (by unfold U; ring)

theorem exists_remainder (x s μ ν : T) (hx : x ≠ 0) (hp : 0 < ord T x)
    (hs : ord T x ≤ ord T s) (hμ : 0 < ord T (x ^ 5 * μ)) (hν : 0 < ord T (x ^ 5 * ν)) :
    ∃ r : Chart T, r ∈ small T ∧ IsRemainder T x s μ ν r := by
  haveI := chart_henselian T
  let a : O := ⟨x, (ord_nonneg_iff_mem_integer T _).mp hp.le⟩
  have hd : 0 ≤ ord T (s / x) := by
    rw [← WithTop.add_le_add_iff_right ((ord_ne_top_iff T).mpr hx), zero_add,
      ← ord_mul, div_mul_cancel₀ _ hx]
    exact hs
  let d : O := ⟨s / x, (ord_nonneg_iff_mem_integer T _).mp hd⟩
  let b : O := ⟨x ^ 5 * μ, (ord_nonneg_iff_mem_integer T _).mp hμ.le⟩
  let c : O := ⟨x ^ 5 * ν, (ord_nonneg_iff_mem_integer T _).mp hν.le⟩
  let U := 1 + chartC T d * chartX T
  let Y := chartC T a * U
  have hu : IsUnit (1 + Y) :=
    one_add_unit ((small T).mul_mem_right U (small_C T (a := a) hp))
  let P := U ^ 5 * (chartC T b + chartC T c * Y)
  have hP : P ∈ small T := (small T).mul_mem_left _ ((small T).add_mem
    (small_C T (a := b) hμ) ((small T).mul_mem_right _ (small_C T (a := c) hν)))
  refine ⟨P * Ring.inverse ((1 + Y) ^ 2), (small T).mul_mem_right _ hP, a, d, b, c,
    rfl, rfl, rfl, rfl, hu, ?_⟩
  exact Ring.inverse_mul_cancel_right _ _ (hu.pow 2)

theorem positive_root_unique {r v w : T} (hv : 0 < ord T v) (hw : 0 < ord T w)
    (hv' : v ^ 3 - v = r) (hw' : w ^ 3 - w = r) : v = w := by
  haveI := integral_henselian T
  let a : O := ⟨v, (ord_nonneg_iff_mem_integer T _).mp hv.le⟩
  let b : O := ⟨w, (ord_nonneg_iff_mem_integer T _).mp hw.le⟩
  have ha : a ∈ m := (ord_pos_iff_mem_maximalIdeal T a).mp hv
  have hb : b ∈ m := (ord_pos_iff_mem_maximalIdeal T b).mp hw
  have h : a ^ 3 - a ∈ m := (m).sub_mem ((m).pow_mem_of_mem ha 3 (by decide)) ha
  have he : b ^ 3 - b = a ^ 3 - a := Subtype.ext (hw'.trans hv'.symm)
  have e := (unique_small_root h).unique (y₁ := a) (y₂ := b) ⟨ha, rfl⟩ ⟨hb, he⟩
  exact congrArg Subtype.val e

end Chart

section Reduction

variable (T : Type*) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]

/-- A single completed chart trivializing the remainder, together with
the resulting identities on all integral sections. -/
structure Reduction (M : ℕ) (A J B C₀ μ ν : T) (Φ : T → T) (x s : T)
    (r w : Chart T) : Prop where
  center : IsCenter A J B x
  scale : A * s ^ 4 = 1
  center_val : (9 : ℕ) • ord T x = ↑(2 * (M : ℤ))
  scale_val : (4 : ℕ) • ord T s = ↑(M : ℤ)
  quadratic : B * s ^ 2 ∈ ringOfIntegers T
  formal_remainder : IsRemainder T x s μ ν r
  remainder_small : r ∈ small T
  solution_small : w ∈ small T
  formal_equation : w ^ 3 - w = r
  formal_unique : ∀ t ∈ small T, t ^ 3 - t = r → t = w
  on_chart : ∀ z : ringOfIntegers T,
    let y := x + s * (z : T)
    let t := chartEval T z w
    let b := q A B x * s * (z : T) + t
    1 + y ≠ 0 ∧ (9 : ℕ) • ord T y = ↑(2 * (M : ℤ)) ∧
      0 < ord T t ∧ t ^ 3 - t = remainder μ ν y ∧
      (∀ v : T, 0 < ord T v → v ^ 3 - v = remainder μ ν y → v = t) ∧
      Φ y = (C₀ + phase A J B x) + (z : T) ^ 4 + B * s ^ 2 * (z : T) ^ 2 + (b ^ 3 - b)

variable [CharP T 3] (M : ℕ) (hM : 0 < M)

/-- The solution is the negative Artin–Schreier series, to every precision
in the defining ideal of the completed chart. -/
theorem Reduction.congruence {T : Type*} [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [CharP T 3] {M : ℕ} {A J B C₀ μ ν : T}
    {Φ : T → T} {x s : T} {r w : Chart T} (h : Reduction T M A J B C₀ μ ν Φ x s r w)
    (n : ℕ) : w + ∑ j ∈ Finset.range n, r ^ (3 ^ j : ℕ) ∈ (small T) ^ (3 ^ n : ℕ) := by
  haveI : CharP (ringOfIntegers T) 3 :=
    (RingHom.charP_iff _ (show Function.Injective (ringOfIntegers T).subtype from
      Subtype.val_injective) 3).mpr inferInstance
  haveI : CharP (Chart T) 3 := (RingHom.charP_iff (chartC T) (by
    intro a b e
    apply Subtype.ext
    simpa only [eval_C_chart] using congrArg (chartEval T 0) e) 3).mp inferInstance
  have he : w + ∑ j ∈ Finset.range n, r ^ (3 ^ j : ℕ) = w ^ (3 ^ n : ℕ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, ← h.formal_equation,
        sub_pow_char_pow, add_sub_cancel, pow_succ' (3 : ℕ), pow_mul]
  rw [he]
  exact Ideal.pow_mem_pow h.solution_small _

include hM in
/-- A center and a scale determine a reduction for either rational phase. -/
theorem reduce_at_center (A J B C₀ μ ν : T) (Φ : T → T)
    (hA : ord T A = ↑(-(M : ℤ))) (hJ : ord T J = ↑(-(M : ℤ)))
    (hB : ↑(-(M : ℤ)) ≤ (2 : ℕ) • ord T B)
    (hμ : ↑(-(M : ℤ)) ≤ ord T μ) (hν : ↑(-(M : ℤ)) ≤ ord T ν)
    (hΦ : ∀ y, 1 + y ≠ 0 → Φ y = C₀ + phase A J B y + remainder μ ν y)
    (x s : T) (hx : IsCenter A J B x) (hs : A * s ^ 4 = 1) :
    ∃ r w, Reduction T M A J B C₀ μ ν Φ x s r w := by
  have hM' : 0 < (M : ℤ) := by omega
  have ho := center_order T M hM' A J B hA hJ hB x hx
  have ht := scale_order T M A hA s hs
  have hx0 : x ≠ 0 := by
    intro h
    have hj : J = 0 := by simpa [IsCenter, h] using hx
    exact ((ord_ne_top_iff T).mp (by rw [hJ]; exact WithTop.coe_ne_top)) hj
  have hle : ord T x ≤ ord T s := by
    have hs0 : s ≠ 0 := by intro h; simp [h] at hs
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff T).mpr hx0)
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff T).mpr hs0)
    rw [← hi, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at ho
    rw [← hj, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at ht
    rw [← hi, ← hj, WithTop.coe_le_coe]
    omega
  have hr (a : T) (ha : ↑(-(M : ℤ)) ≤ ord T a) : 0 < ord T (x ^ 5 * a) := by
    obtain ⟨hp, he⟩ := term_bound M hM x ho.ge 5 le_rfl a ha
    exact hp.trans_le he
  obtain ⟨r, hr', hres⟩ := exists_remainder T x s μ ν hx0
    (disk_positive M hM x ho.ge) hle (hr μ hμ) (hr ν hν)
  haveI := chart_henselian T
  obtain ⟨w, ⟨hw, he⟩, hw'⟩ := unique_small_root hr'
  refine ⟨r, w, hx, hs, ho, ht, quadratic_integral T M A B hA hB s hs, hres, hr', hw, he,
    fun t ht h => hw' t ⟨ht, h⟩, ?_⟩
  intro z
  have hz := chart_order T M hM' A J B hA hJ hB x s hx hs z z.property
  have hne := (disk_unit M hM _ hz.ge).2
  have hwz := eval_small T z hw
  have has : chartEval T z w ^ 3 - chartEval T z w = remainder μ ν (x + s * z) := by
    rw [← map_pow, ← map_sub, he, eval_remainder T hres hx0]
  refine ⟨hne, hz, hwz, has, fun v hv hv' => positive_root_unique T hv hwz hv' has, ?_⟩
  rw [hΦ _ hne, chart_phase hx hs, add_pow_char _ _ 3, ← has]
  ring


include hM in
theorem reduce_one_at_center (β : T) (hβ : ord T β = ↑(-(M : ℤ))) (x s : T)
    (hx : IsCenter (-β) β 0 x) (hs : (-β) * s ^ 4 = 1) :
    ∃ r w, Reduction T M (-β) β 0 0 β β
      (fun y => -β / (1 + y) + β * (1 + y) ^ 2) x s r w := by
  obtain ⟨hA, hJ, hB⟩ := coefficients_one M β hβ
  refine reduce_at_center T M hM (-β) β 0 0 β β _ hA hJ hB hβ.ge hβ.ge ?_ x s hx hs
  intro y hy
  rw [phase_one β y hy, zero_add, phase, remainder]
  congr 1
  field_simp

include hM in
theorem reduce_two_at_center (a c : T) (ha : ord T a = ↑(-(M : ℤ)))
    (hc : ↑(-(M : ℤ)) ≤ (2 : ℕ) • ord T c) (x s : T)
    (hx : IsCenter (-a + c) (-(a + c)) c x) (hs : (-a + c) * s ^ 4 = 1) :
    ∃ r w, Reduction T M (-a + c) (-(a + c)) c (-c) (-c) (-(-a + c))
      (fun y => a / (1 + y) ^ 2 + c / (1 + y) + (-a + c) * (1 + y)) x s r w := by
  obtain ⟨hA, hJ, hB⟩ := coefficients_two M hM a c ha hc
  have hc' : ↑(-(M : ℤ)) ≤ ord T (-c) := by
    rw [ord_neg]
    by_cases h : ord T c = ⊤
    · rw [h]; exact le_top
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← hi, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hc
    rw [← hi, WithTop.coe_le_coe]
    omega
  refine reduce_at_center T M hM _ _ _ _ _ _ _ hA hJ hB hc' (by rw [ord_neg, hA]) ?_ x s hx hs
  intro y hy
  rw [phase_two a c y hy, phase, remainder]
  ring

end Reduction

section Existence

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [CharP L 3] (M : ℕ) (hM : 0 < M)

include hM in
/-- Reduction of the Swan-one phase over a finite Galois extension.
The initial order is measured in the field of the critical point. -/
theorem reduction_one (β : L) (hβ : ord L β = ↑(-(M : ℤ))) :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra L T) (_ : ValuativeExtension L T)
      (_ : Module.Finite L T) (_ : IsGalois L T) (_ : CharP T 3) (x s : T) (r w : Chart T),
      let b := algebraMap L T β
      Reduction T (ramificationIndex L T * M) (-b) b 0 0 b b
        (fun y => -b / (1 + y) + b * (1 + y) ^ 2) x s r w := by
  have hb0 : β ≠ 0 := (ord_ne_top_iff L).mp (by rw [hβ]; exact WithTop.coe_ne_top)
  obtain ⟨T, f, v, t, l, e, v', fin, gal, p, x, s, hx, hs⟩ :=
    exists_center_scale L (-β) β 0 (neg_ne_zero.mpr hb0)
  rw [map_neg, map_zero] at hx
  rw [map_neg] at hs
  have hb : ord T (algebraMap L T β) = ↑(-((ramificationIndex L T * M : ℕ) : ℤ)) := by
    rw [ord_algebraMap, hβ, ← WithTop.coe_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_neg]
  obtain ⟨r, w, hr⟩ :=
    reduce_one_at_center T _ (Nat.mul_pos (ramificationIndex_pos L T) hM) _ hb x s hx hs
  exact ⟨T, f, v, t, l, e, v', fin, gal, p, x, s, r, w, hr⟩

include hM in
/-- Reduction of the Swan-two phase, allowing zero linear polar coefficient. -/
theorem reduction_two (a c : L) (ha : ord L a = ↑(-(M : ℤ)))
    (hc : ↑(-(M : ℤ)) ≤ (2 : ℕ) • ord L c) :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra L T) (_ : ValuativeExtension L T)
      (_ : Module.Finite L T) (_ : IsGalois L T) (_ : CharP T 3) (x s : T) (r w : Chart T),
      let a' := algebraMap L T a
      let c' := algebraMap L T c
      Reduction T (ramificationIndex L T * M) (-a' + c') (-(a' + c')) c' (-c') (-c') (-(-a' + c'))
        (fun y => a' / (1 + y) ^ 2 + c' / (1 + y) + (-a' + c') * (1 + y)) x s r w := by
  have hA0 : -a + c ≠ 0 := (ord_ne_top_iff L).mp (by
    rw [(coefficients_two M hM a c ha hc).1]
    exact WithTop.coe_ne_top)
  obtain ⟨T, f, v, t, l, e, v', fin, gal, p, x, s, hx, hs⟩ :=
    exists_center_scale L (-a + c) (-(a + c)) c hA0
  simp only [map_neg, map_add] at hx hs
  have ha' : ord T (algebraMap L T a) = ↑(-((ramificationIndex L T * M : ℕ) : ℤ)) := by
    rw [ord_algebraMap, ha, ← WithTop.coe_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_neg]
  have hc' : ↑(-((ramificationIndex L T * M : ℕ) : ℤ)) ≤ 2 • ord T (algebraMap L T c) := by
    rw [ord_algebraMap, smul_comm (2 : ℕ) (ramificationIndex L T)]
    have h := nsmul_le_nsmul_right hc (ramificationIndex L T)
    rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_neg] at h
    simpa only [Nat.cast_mul] using h
  obtain ⟨r, w, hr⟩ :=
    reduce_two_at_center T _ (Nat.mul_pos (ramificationIndex_pos L T) hM) _ _ ha' hc' x s hx hs
  exact ⟨T, f, v, t, l, e, v', fin, gal, p, x, s, r, w, hr⟩

end Existence

end

end GL3LLC.Fourier.Quartic
