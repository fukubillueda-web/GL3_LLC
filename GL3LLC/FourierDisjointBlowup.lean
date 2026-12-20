import GL3LLC.FourierBlowupChart

/-!
# Equal and disjoint blowup disks

Equal-radius disks give the same blowup ideal when their centers differ by
a multiple of the radius. Otherwise the second center ideal is principal
on the completed chart of the first disk.
-/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.Fourier.Quartic

variable (T : Type*) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]

local notation "O" => ringOfIntegers T

private theorem quotient_nonneg {a d : O} (hd : (d : T) ≠ 0)
    (h : ord T (d : T) ≤ ord T (a : T)) :
    0 ≤ ord T ((a : T) / d) := by
  rw [← WithTop.add_le_add_iff_right ((ord_ne_top_iff T).mpr hd), zero_add, ← ord_mul,
    div_mul_cancel₀ _ hd]
  exact h

private theorem radius_dvd {a d : O} (h : ord T (d : T) ≤ ord T (a : T)) : d ∣ a := by
  by_cases hd : (d : T) = 0
  · rw [hd, ord_zero, top_le_iff] at h
    have ha : (a : T) = 0 := by
      by_contra he
      exact ((ord_ne_top_iff T).mpr he) h
    exact (show a = 0 from Subtype.ext ha) ▸ dvd_zero _
  exact ⟨⟨_, (ord_nonneg_iff_mem_integer T _).mp (quotient_nonneg T hd h)⟩,
    Subtype.ext (mul_div_cancel₀ (a : T) hd).symm⟩

private theorem radius_factor {a d : O} (h : ord T (d : T) < ord T (a : T)) :
    ∃ q : O, a = d * q ∧ 0 < ord T (q : T) := by
  obtain ⟨q, hq⟩ := radius_dvd T h.le
  refine ⟨q, hq, ?_⟩
  rw [← WithTop.add_lt_add_iff_right h.ne_top, zero_add, ← ord_mul, mul_comm]
  rwa [hq] at h

variable (b b' r r' : ringOfIntegers T)

private theorem center_le (hr : ord T (r : T) = ord T (r' : T))
    (h : ord T (r : T) ≤ ord T ((b : T) - b')) :
    blowupIdeal T b r ≤ blowupIdeal T b' r' := by
  obtain ⟨u, hu⟩ := radius_dvd T (a := b-b') (d := r') (hr.ge.trans h)
  obtain ⟨v, hv⟩ := radius_dvd T (a := r) (d := r') hr.ge
  rw [blowupIdeal, blowupIdeal, Ideal.span_le, Set.pair_subset_iff]
  constructor
  · refine Ideal.mem_span_pair.mpr ⟨1,-C u,?_⟩
    have he := congrArg (C : O →+* O[X]) hu
    rw [_root_.map_sub, _root_.map_mul] at he
    linear_combination he
  · refine Ideal.mem_span_pair.mpr ⟨0,C v,?_⟩
    rw [zero_mul, zero_add, ← C.map_mul, mul_comm v, ← hv]

/-- Equal-radius disks with congruent centers have identical center ideals. -/
theorem blowupIdeal_eq (hr : ord T (r : T) = ord T (r' : T))
    (h : ord T (r : T) ≤ ord T ((b : T) - b')) :
    blowupIdeal T b r = blowupIdeal T b' r' := by
  refine le_antisymm (center_le T b b' r r' hr h) (center_le T b' b r' r hr.symm ?_)
  rwa [← hr, ← neg_sub (b : T) (b' : T), ord_neg]

/-- Membership of the first generator in the second center ideal detects
the center congruence by evaluation at the second center. -/
theorem blowupIdeal_eq_iff (hr : ord T (r : T) = ord T (r' : T)) :
    blowupIdeal T b r = blowupIdeal T b' r' ↔ ord T (r : T) ≤ ord T ((b : T) - b') := by
  refine ⟨fun he => ?_, blowupIdeal_eq T b b' r r' hr⟩
  have hmem : X - C b' ∈ blowupIdeal T b r := he.symm ▸
    (show X - C b' ∈ blowupIdeal T b' r' from Ideal.subset_span (Set.mem_insert _ _))
  obtain ⟨u,v,heval⟩ := Ideal.mem_span_pair.mp hmem
  have ht := congrArg (eval b) heval
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add] at ht
  change ord T (r : T) ≤ ord T ((ringOfIntegers T).subtype (b-b'))
  rw [← ht, _root_.map_mul, ord_mul]
  exact le_add_of_nonneg_left ((ord_nonneg_iff_mem_integer T _).mpr (v.eval b).property)

/-- On a disjoint chart, the other center's defining linear polynomial is
the difference of the centers times a principal unit. -/
theorem coordinate_sub_factor (h : ord T ((b : T) - b') < ord T (r : T)) :
    ∃ q : O, r = (b-b') * q ∧ 0 < ord T (q : T) ∧
      IsUnit (1 + chartC T q * chartX T) ∧
      coordinate T b r - chartC T b' = chartC T (b-b') * (1 + chartC T q * chartX T) := by
  obtain ⟨q,hq,hpos⟩ := radius_factor T (d := b-b') (a := r) h
  refine ⟨q,hq,hpos,one_add_small_unit T ((small T).mul_mem_right _ (small_C T hpos)),?_⟩
  rw [coordinate, hq, _root_.map_mul, _root_.map_sub]
  ring

/-- The other center ideal becomes principal on this completed blowup chart. -/
theorem disjoint_chart_ideal (hr : ord T (r : T) = ord T (r' : T))
    (h : ord T ((b : T) - b') < ord T (r : T)) :
    Ideal.span {coordinate T b r - chartC T b', chartC T r'} =
      Ideal.span {chartC T (b-b')} := by
  obtain ⟨q,_,_,hu,he⟩ := coordinate_sub_factor T b b' r h
  obtain ⟨q',hq'⟩ := radius_dvd T (a := r') (d := b-b') (h.le.trans hr.le)
  rw [Ideal.span_insert, he, Ideal.span_singleton_mul_right_unit hu, sup_eq_left,
    Ideal.span_singleton_le_span_singleton]
  exact ⟨chartC T q', by rw [← _root_.map_mul, ← hq']⟩

theorem disjoint_chart_map (hr : ord T (r : T) = ord T (r' : T))
    (h : ord T ((b : T) - b') < ord T (r : T)) :
    (blowupIdeal T b' r').map (eval₂RingHom (chartC T) (coordinate T b r)) =
      Ideal.span {chartC T (b-b')} := by
  rw [blowupIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    _root_.map_sub, coe_eval₂RingHom, eval₂_X, eval₂_C, eval₂_C]
  exact disjoint_chart_ideal T b b' r r' hr h

/-- There is no common special point on a chart where the two affine
coordinates are regular and the center difference is a nonzerodivisor.
After cancellation the equation reduces to `1 + 0 = 0`. -/
theorem no_common_chart (hr : ord T (r : T) = ord T (r' : T))
    (h : ord T ((b : T) - b') < ord T (r : T))
    {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (f : O →+* R) (π : R →+* S)
    (hc : IsLeftRegular (f (b-b')))
    (hs : ∀ t : O, 0 < ord T (t : T) → π (f t) = 0) (x y : R) :
    f b + f r * x ≠ f b' + f r' * y := by
  obtain ⟨q,hq,hpos⟩ := radius_factor T (d := b-b') (a := r) h
  obtain ⟨q',hq',hpos'⟩ := radius_factor T (d := b-b') (a := r') (h.trans_eq hr)
  intro he
  have hcancel : 1 + f q * x = f q' * y := by
    apply hc
    dsimp
    rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← _root_.map_mul, ← _root_.map_mul,
      ← hq, ← hq', _root_.map_sub]
    linear_combination he
  have hred := congrArg π hcancel
  rw [_root_.map_add, _root_.map_one, _root_.map_mul, _root_.map_mul, hs q hpos, hs q' hpos',
    zero_mul, zero_mul, add_zero] at hred
  exact one_ne_zero hred

theorem disjoint_integral (hr : ord T (r : T) = ord T (r' : T))
    (h : ord T ((b : T) - b') < ord T (r : T)) (x y : O) :
    b + r*x ≠ b' + r'*y := by
  have hd : b-b' ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, sub_self, ord_zero] at h
    exact not_top_lt h
  exact no_common_chart T b b' r r' hr h (RingHom.id O) (IsLocalRing.residue O)
    (fun _ _ => mul_left_cancel₀ hd)
    (fun t ht => (IsLocalRing.residue_eq_zero_iff t).mpr ((ord_pos_iff_mem_maximalIdeal T t).mp ht)) x y

theorem disjoint_coordinate (hr : ord T (r : T) = ord T (r' : T))
    (h : ord T ((b : T) - b') < ord T (r : T)) (x y : Chart T) :
    chartC T b + chartC T r * x ≠ chartC T b' + chartC T r' * y := by
  let π := (specialFiber T).toRingHom.comp (Ideal.Quotient.mk (small T))
  refine no_common_chart T b b' r r' hr h (chartC T) π ?_ ?_ x y
  · exact fun _ _ => chartC_cancel T (d := b-b') ((ord_ne_top_iff T).mp h.ne_top)
  · intro t ht
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (small_C T ht), _root_.map_zero]

end GL3LLC.Fourier.Quartic
