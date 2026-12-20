import GL3LLC.WittReciprocity
import GL3LLC.LaurentWittLift
import GL3LLC.WittGhostEstimate

/-!
# The Brylinski filtration over Laurent coefficient rings

After the substitution `u ↦ u^(3^n)`, multiply a vector of length `n+1`
by the Teichmüller vector of `u^N`. Its coordinates are all power series
exactly when the original vector belongs to filtration `N`. This realizes
the filtration as the inverse image of an additive subgroup and works in
the presence of zero divisors.
-/

open scoped LaurentSeries PowerSeries

namespace GL3LLC.WittPolar

open HahnSeries

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {n N : ℕ}

/-- Brylinski filtration of index `N` over a Laurent coefficient ring.
The convention `order 0 = 0` gives the correct inequalities for `N ≥ 0`. -/
def RingFil (N : ℕ) (a : TruncatedWittVector 3 (n+1) R⸨X⸩) : Prop :=
  ∀ i : Fin (n+1), -(N : ℤ) ≤ (3 : ℤ) ^ (n - i.val) * (a.coeff i).order

section Teichmuller

open WittVector

omit [CommRing R] in
private theorem teich_coeff_rat (t : MvPolynomial R ℚ) (x : WittVector 3 (MvPolynomial R ℚ)) :
    teichmuller 3 t * x = WittVector.mk 3 fun i => t ^ (3 ^ i) * x.coeff i := by
  apply (ghostMap.bijective_of_invertible 3 (MvPolynomial R ℚ)).injective
  funext j
  rw [ghostMap_apply, ghostMap_apply, map_mul, ghostComponent_teichmuller,
    ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [WittVector.coeff_mk, mul_pow, ← pow_mul, ← _root_.pow_add, Nat.add_sub_of_le hij]
  ring

omit [CommRing R] in
private theorem teich_coeff_int (t : MvPolynomial R ℤ) (x : WittVector 3 (MvPolynomial R ℤ))
    (i : ℕ) : (teichmuller 3 t * x).coeff i = t ^ (3 ^ i) * x.coeff i := by
  let f : MvPolynomial R ℤ →+* MvPolynomial R ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  apply (show Function.Injective f from MvPolynomial.map_injective _ Int.cast_injective)
  rw [← WittVector.map_coeff, map_mul, WittVector.map_teichmuller, teich_coeff_rat,
    WittVector.coeff_mk, WittVector.map_coeff, map_mul, map_pow]

/-- Teichmüller multiplication acts on coordinate `i` by the `3^i`-th
power. The ghost identity descends first to integral polynomials and
then to arbitrary coefficient rings. -/
theorem teichmuller_mul_coeff (t : R) (x : WittVector 3 R) (i : ℕ) :
    (teichmuller 3 t * x).coeff i = t ^ (3 ^ i) * x.coeff i := by
  obtain ⟨t, rfl⟩ := MvPolynomial.counit_surjective R t
  obtain ⟨x, rfl⟩ := WittVector.map_surjective _ (MvPolynomial.counit_surjective R) x
  rw [← WittVector.map_teichmuller, ← map_mul, WittVector.map_coeff, teich_coeff_int,
    map_mul, map_pow, WittVector.map_coeff]

theorem truncate_teichmuller_mul_coeff (t : R) (a : TruncatedWittVector 3 n R) (i : Fin n) :
    (WittVector.truncate n (teichmuller 3 t) * a).coeff i = t ^ (3 ^ i.val) * a.coeff i := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective 3 n R a
  rw [← map_mul, coeff_truncate, coeff_truncate, teichmuller_mul_coeff]

end Teichmuller

section Dilation

open WittLift

private def dilate (R : Type) [CommRing R] (n : ℕ) : R⸨X⸩ →+* R⸨X⸩ :=
  embDomainRingHom (AddMonoidHom.mulLeft ((3 : ℤ) ^ n))
    (fun _ _ h => mul_left_cancel₀ (by positivity : (3 : ℤ) ^ n ≠ 0) h)
    (fun _ _ => Int.mul_le_mul_left (by positivity : (0 : ℤ) < 3 ^ n))

private theorem from_dilate (j : ℤ) (x : R⸨X⸩) (hj : j ≤ 0) :
    From j (dilate R n x) ↔ j ≤ (3 : ℤ) ^ n * x.order := by
  by_cases h : x = 0
  · simp [h, From, hj]
  rw [from_iff, dilate, embDomainRingHom_apply, orderTop_embDomain,
    ← order_eq_orderTop_of_ne_zero h, WithTop.map_coe, WithTop.coe_le_coe]
  rfl

private theorem from_shift (j : ℤ) (x : R⸨X⸩) :
    From 0 (single j 1 * x) ↔ From (-j) x := by
  constructor
  · intro h i hi
    have hh := h (i+j) (by omega)
    rwa [coeff_single_mul, add_sub_cancel_right, one_mul] at hh
  · intro h i hi
    rw [coeff_single_mul, one_mul, h _ (by omega)]

/-- Dilate exponents and then shift the coordinates by Teichmüller
multiplication. -/
private def scaled (N : ℕ) (a : TruncatedWittVector 3 (n+1) R⸨X⸩) :
    TruncatedWittVector 3 (n+1) R⸨X⸩ :=
  WittVector.truncate (n+1) (WittVector.teichmuller 3 (single (N : ℤ) (1 : R))) *
    mapW (n+1) (dilate R n) a

private theorem scaled_integral (N : ℕ) (a : TruncatedWittVector 3 (n+1) R⸨X⸩)
    (i : Fin (n+1)) :
    From 0 ((scaled N a).coeff i) ↔
      -(N : ℤ) ≤ (3 : ℤ) ^ (n - i.val) * (a.coeff i).order := by
  rw [scaled, truncate_teichmuller_mul_coeff, mapW_coeff, single_pow, one_pow,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, from_shift, from_dilate _ _ (by
      exact neg_nonpos.mpr (by positivity))]
  conv_lhs =>
    rhs
    lhs
    rw [← Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt), _root_.pow_add]
  rw [mul_assoc, ← mul_neg, Int.mul_le_mul_left (by positivity)]

private theorem exists_powerSeries_iff (x : R⸨X⸩) :
    (∃ y : R⟦X⟧, (y : R⸨X⸩) = x) ↔ From 0 x := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [PowerSeries.coeff_coe, if_pos hi]
  · intro h
    refine ⟨PowerSeries.mk fun n => x.coeff n, ?_⟩
    ext i
    rw [PowerSeries.coeff_coe]
    split
    · exact (h i (by assumption)).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (by omega)]

private theorem ringFil_iff_scaled (N : ℕ) (a : TruncatedWittVector 3 (n+1) R⸨X⸩) :
    RingFil N a ↔ ∃ b : TruncatedWittVector 3 (n+1) R⟦X⟧,
      mapW (n+1) (ofPowerSeries ℤ R) b = scaled N a := by
  constructor
  · intro h
    have hex (i : Fin (n+1)) : ∃ x : R⟦X⟧, (x : R⸨X⸩) = (scaled N a).coeff i :=
      (exists_powerSeries_iff _).mpr ((scaled_integral N a i).mpr (h i))
    choose f hf using hex
    refine ⟨TruncatedWittVector.mk 3 f, ?_⟩
    ext1 i
    exact hf i
  · rintro ⟨b, hb⟩ i
    apply (scaled_integral N a i).mp
    rw [← hb]
    exact (exists_powerSeries_iff _).mp ⟨b.coeff i, rfl⟩

end Dilation

variable {a b : TruncatedWittVector 3 (n+1) R⸨X⸩}

theorem RingFil.add (ha : RingFil N a) (hb : RingFil N b) : RingFil N (a + b) := by
  obtain ⟨u, hu⟩ := (ringFil_iff_scaled _ _).mp ha
  obtain ⟨v, hv⟩ := (ringFil_iff_scaled _ _).mp hb
  apply (ringFil_iff_scaled _ _).mpr
  exact ⟨u + v, by rw [map_add, hu, hv, scaled, scaled, scaled, map_add, mul_add]⟩

theorem RingFil.neg (ha : RingFil N a) : RingFil N (-a) := by
  obtain ⟨u, hu⟩ := (ringFil_iff_scaled _ _).mp ha
  apply (ringFil_iff_scaled _ _).mpr
  exact ⟨-u, by rw [map_neg, hu, scaled, scaled, map_neg, mul_neg]⟩

theorem RingFil.sub (ha : RingFil N a) (hb : RingFil N b) : RingFil N (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem RingFil.zero (N : ℕ) : RingFil N (0 : TruncatedWittVector 3 (n+1) R⸨X⸩) := by
  intro i
  simp

theorem RingFil.mono {M : ℕ} (ha : RingFil N a) (h : N ≤ M) : RingFil M a :=
  fun i => le_trans (neg_le_neg (Int.ofNat_le.mpr h)) (ha i)

/-- Coefficient specialization can raise the order. The zero image
automatically satisfies every nonnegative filtration bound. -/
theorem RingFil.map (ha : RingFil N a) (f : R →+* S) :
    RingFil N (mapW (n+1) (WittLift.map f) a) := by
  intro i
  rw [mapW_coeff]
  by_cases h : WittLift.map f (a.coeff i) = 0
  · simp [h]
  apply le_trans (ha i)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply order_le_of_coeff_ne_zero
  intro he
  apply h
  exact coeff_order_eq_zero.mp (by rw [WittLift.map_coeff, he, map_zero])

/-- An injective coefficient change also detects the filtration. -/
theorem ringFil_map_iff (f : R →+* S) (hf : Function.Injective f) :
    RingFil N (mapW (n+1) (WittLift.map f) a) ↔ RingFil N a := by
  refine ⟨?_, fun h => h.map f⟩
  intro h i
  by_cases hz : a.coeff i = 0
  · simp [hz]
  have hi := h i
  rw [mapW_coeff] at hi
  apply le_trans hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply order_le_of_coeff_ne_zero
  rw [WittLift.map_coeff, ← map_zero f]
  exact hf.ne (coeff_order_eq_zero.not.mpr hz)

variable {k : Type} [Field k] {x y : Vector k n}

theorem ringFil_iff_fil (N : ℕ) (a : Vector k n) : RingFil N a ↔ Fil N a := Iff.rfl

theorem Fil.ringFil (h : Fil N x) : RingFil N x := h

theorem RingFil.fil (h : RingFil N x) : Fil N x := h

theorem Fil.mono {M : ℕ} (hx : Fil N x) (h : N ≤ M) : Fil M x := (hx.ringFil.mono h).fil

theorem Fil.map {l : Type} [Field l] (hx : Fil N x) (f : k →+* l) :
    Fil N (mapW (n+1) (WittLift.map f) x) := (hx.ringFil.map f).fil

theorem Fil.add (hx : Fil N x) (hy : Fil N y) : Fil N (x + y) :=
  (hx.ringFil.add hy.ringFil).fil

theorem Fil.neg (hx : Fil N x) : Fil N (-x) := hx.ringFil.neg.fil

theorem Fil.sub (hx : Fil N x) (hy : Fil N y) : Fil N (x - y) :=
  (hx.ringFil.sub hy.ringFil).fil

end

end GL3LLC.WittPolar
