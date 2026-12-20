import GL3LLC.FourierQuarticBranch

/-!
# The quartic comparison on the generic fiber

A field-valued point of the completed chart need not come with a
valuation. The unit conditions and cleared equations of the chart
give the two rational phases and the tame translation at every such point.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier.Quartic

variable {T : Type*} [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] {F : Type*} [Field F]
  {M n m : ℕ} {x s b c : T} {ρ z₀ r w : Chart T}

/-- The tame lift and translation survive evaluation in any field
containing the coefficient field. -/
theorem SourceBranch.generic_eval (h : SourceBranch T M n m x s b c ρ z₀)
    (i : T →+* F) (e : Chart T →+* F)
    (he : ∀ t : ringOfIntegers T, e (chartC T t) = i t) :
    let X := i x + i s * e (chartX T)
    1 + X ≠ 0 ∧ 1 + i c * X ≠ 0 ∧
      e ρ ^ (3 * n + 1) = 1 + (X ^ 3 - i c * X) / (1 + i c * X) ∧
      e z₀ ^ 3 - e z₀ = i b * (1 + i c * X) / (1 + X) ^ m *
        (e ρ ^ (3 * n + 1) - e ρ) := by
  obtain ⟨x₀, s₀, d, c₀, η, B, hx, hs, hd, hc, hu, hv, hη, hb, h'⟩ := h
  have hu' := (hu.map e).ne_zero
  have hv' := (hv.map e).ne_zero
  have hη' := congrArg e hη
  have hb' := congrArg e hb
  have hr := congrArg e h'.rho_eq
  have hz := congrArg e h'.translation
  simp only [coordinate, map_mul, map_add, map_sub, map_one, map_pow, he, hx, hs, hc]
    at hu' hv' hη' hb' hr hz
  refine ⟨hu', hv', ?_, ?_⟩
  · rw [hr, (eq_div_iff hv').mpr hη']
  have hd' := (map_ne_zero_iff i i.injective).mpr h'.denominator_ne
  have ht := (eq_div_iff hd').mpr ((mul_comm _ _).trans hz)
  rw [ht, hd, map_inv₀, (eq_div_iff (pow_ne_zero m hu')).mpr hb', div_inv_eq_mul]
  ring

/-- The cleared remainder equation and its unit condition give the
rational remainder on the whole generic fiber. -/
theorem IsRemainder.generic_eval {μ ν : T} (h : IsRemainder T x s μ ν r)
    (hx : x ≠ 0) (i : T →+* F) (e : Chart T →+* F)
    (he : ∀ t : ringOfIntegers T, e (chartC T t) = i t) :
    let X := i x + i s * e (chartX T)
    1 + X ≠ 0 ∧ e r = remainder (i μ) (i ν) X := by
  obtain ⟨a, d, b, c, ha, hd, hb, hc, hu, hr⟩ := h
  have hx' := (map_ne_zero_iff i i.injective).mpr hx
  let U := 1 + (i s / i x) * e (chartX T)
  have hU : i x * U = i x + i s * e (chartX T) := by
    unfold U
    field_simp
  have hf := congrArg e hr
  have hn := (hu.map e).ne_zero
  simp only [map_one, map_mul, map_add, map_pow, he, ha, hd, hb, hc, map_div₀] at hf hn
  dsimp only
  rw [← hU, remainder, eq_div_iff (pow_ne_zero 2 hn)]
  exact ⟨hn, hf.trans (by unfold U; ring)⟩

namespace Reduction

variable [CharP F 3]

/-- The centering equation over the coefficient field and the formal
Artin–Schreier equation specialize simultaneously. -/
theorem generic_phase {A J B C₀ μ ν : T} {Φ : T → T}
    (h : Reduction T M A J B C₀ μ ν Φ x s r w)
    (i : T →+* F) (e : Chart T →+* F)
    (he : ∀ t : ringOfIntegers T, e (chartC T t) = i t) :
    let Z := e (chartX T)
    let X := i x + i s * Z
    let b' := i (q A B x * s) * Z + e w
    1 + X ≠ 0 ∧
      i C₀ + phase (i A) (i J) (i B) X + remainder (i μ) (i ν) X =
        i (C₀ + phase A J B x) + Z ^ 4 + i (B * s ^ 2) * Z ^ 2 + (b' ^ 3 - b') := by
  have hx : x ≠ 0 := by
    intro h0
    have hv := h.center_val
    rw [h0, ord_zero, show 9 = Nat.succ 8 from rfl, succ_nsmul, WithTop.add_top] at hv
    exact WithTop.top_ne_coe hv
  obtain ⟨hn, hr⟩ := h.formal_remainder.generic_eval hx i e he
  have hw : e w ^ 3 - e w = e r := by rw [← map_pow, ← map_sub, h.formal_equation]
  have hcenter : IsCenter (i A) (i J) (i B) (i x) := by
    simpa only [IsCenter, map_mul, map_pow, map_sub, map_add, map_zero] using
      congrArg i (show A ^ 3 * x ^ 9 - B ^ 3 * x ^ 3 + A * x + J = 0 from h.center)
  have hscale : i A * i s ^ 4 = 1 := by rw [← map_pow, ← map_mul, h.scale, map_one]
  refine ⟨hn, ?_⟩
  rw [chart_phase hcenter hscale, add_pow_char _ _ 3, ← hr, ← hw]
  simp only [phase, q, map_mul, map_pow, map_add, map_sub]
  ring

theorem generic_one {β : T}
    (h : Reduction T M (-β) β 0 0 β β
      (fun y => -β / (1 + y) + β * (1 + y) ^ 2) x s r w)
    (i : T →+* F) (e : Chart T →+* F)
    (he : ∀ t : ringOfIntegers T, e (chartC T t) = i t) :
    let Z := e (chartX T)
    let X := i x + i s * Z
    let b' := i (q (-β) 0 x * s) * Z + e w
    1 + X ≠ 0 ∧
      -i β / (1 + X) + i β * (1 + X) ^ 2 =
        i (0 + phase (-β) β 0 x) + Z ^ 4 + i (0 * s ^ 2) * Z ^ 2 + (b' ^ 3 - b') := by
  obtain ⟨hn, hp⟩ := h.generic_phase i e he
  refine ⟨hn, Eq.trans ?_ hp⟩
  rw [phase_one (i β) _ hn, map_zero, zero_add, map_neg, phase, remainder]
  congr 1
  field_simp

theorem generic_two {a c : T}
    (h : Reduction T M (-a + c) (-(a + c)) c (-c) (-c) (-(-a + c))
      (fun y => a / (1 + y) ^ 2 + c / (1 + y) + (-a + c) * (1 + y)) x s r w)
    (i : T →+* F) (e : Chart T →+* F)
    (he : ∀ t : ringOfIntegers T, e (chartC T t) = i t) :
    let Z := e (chartX T)
    let X := i x + i s * Z
    let b' := i (q (-a + c) c x * s) * Z + e w
    1 + X ≠ 0 ∧
      i a / (1 + X) ^ 2 + i c / (1 + X) + (-i a + i c) * (1 + X) =
        i (-c + phase (-a + c) (-(a + c)) c x) + Z ^ 4 +
          i (c * s ^ 2) * Z ^ 2 + (b' ^ 3 - b') := by
  obtain ⟨hn, hp⟩ := h.generic_phase i e he
  refine ⟨hn, Eq.trans ?_ hp⟩
  rw [phase_two (i a) (i c) _ hn, phase, remainder]
  simp only [map_neg, map_add]
  ring

end Reduction

end GL3LLC.Fourier.Quartic
