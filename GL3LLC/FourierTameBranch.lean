import GL3LLC.StrictBetaNormalization

/-!
# The tame branch on the quartic chart

The branch at one and the Artin–Schreier translation at zero are unique
along the distinguished ideal of a Henselian pair. Their valuation bounds
are given with integral orders after ramification.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier.TameBranch

section Henselian

open Polynomial

variable {R : Type*} [CommRing R] [CharP R 3]

/-- The difference of the two phases gains a cube in characteristic three. -/
theorem rho_identity (n : ℕ) (ρ : R) :
    ρ^(3*n+1) - ρ = ρ * (ρ^n - 1)^3 := by
  rw [sub_pow_char (p := 3), one_pow, ← pow_mul, pow_succ, Nat.mul_comm 3 n]
  ring

/-- Translation carries the second Artin–Schreier equation to the first. -/
theorem phase_translation (n : ℕ) (β ρ z₀ z : R)
    (hz₀ : z₀^3 - z₀ = β*(ρ^(3*n+1)-ρ)) :
    (z+z₀)^3 - (z+z₀) = β*(ρ^(3*n+1)-1) ↔ z^3 - z = β*(ρ-1) := by
  rw [add_pow_char]
  constructor
  · intro h
    linear_combination h - hz₀
  · intro h
    linear_combination h + hz₀

variable (I : Ideal R) [HenselianRing R I]

omit [CharP R 3] in
private theorem unit_lift (x : R) (h : Ideal.Quotient.mk I x = 1) : IsUnit x := by
  letI := isLocalHom_of_le_jacobson_bot I HenselianRing.jac
  exact isUnit_of_map_unit (Ideal.Quotient.mk I) x (by rw [h]; exact isUnit_one)

private theorem geom_unit (n : ℕ) {x y : R} (hx : x - 1 ∈ I) (hy : y - 1 ∈ I) :
    IsUnit (∑ j ∈ Finset.range (3*n+1), x^j * y^(3*n+1-1-j)) := by
  have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  have hz : (3 : R ⧸ I) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (Ideal.Quotient.mk I) h3
  rw [← Ideal.Quotient.eq, map_one] at hx hy
  apply unit_lift I
  simp [map_sum, hx, hy, hz]

theorem branch_unit (n : ℕ) {ρ : R} (hρ : ρ - 1 ∈ I) :
    IsUnit (∑ j ∈ Finset.range (3*n+1), ρ^j) := by
  simpa using geom_unit I n hρ (y := 1) (by simp)

/-- The branch through one, for a tame exponent congruent to one modulo three. -/
theorem rho_henselian (n : ℕ) (η : R) (hη : η ∈ I) :
    ∃! ρ : R, ρ^(3*n+1) = 1 + η ∧ ρ - 1 ∈ I := by
  let p := X^(3*n+1) - C (1+η)
  have hp : p.eval 1 ∈ I := by simpa [p] using I.neg_mem hη
  have hd : IsUnit (Ideal.Quotient.mk I (p.derivative.eval 1)) := by
    have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
    have h : p.derivative.eval 1 = 1 := by simp [p, h3]
    simp [h]
  obtain ⟨ρ, hρ, hr⟩ := HenselianRing.is_henselian p
    (monic_X_pow_sub_C _ (by omega)) 1 hp hd
  have he : ρ^(3*n+1) = 1 + η := by simpa [p, IsRoot.def, sub_eq_zero] using hρ
  refine ⟨ρ, ⟨he, hr⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  apply sub_eq_zero.mp
  apply (geom_unit I n hy' hr).mul_left_cancel
  rw [geom_sum₂_mul, hy, he, sub_self, mul_zero]

theorem as_henselian [Nontrivial R] (d : R) (hd : d ∈ I) :
    ∃! z : R, z^3 - z = d ∧ z ∈ I := by
  let p := (X : R[X])^3 - (X+C d)
  have hm : p.Monic := by
    apply (monic_X_pow 3).sub_of_left
    rw [degree_X_pow]
    exact (degree_add_le _ _).trans_lt (max_lt (by simp)
      (degree_C_le.trans_lt (by simp)))
  have hp : p.eval 0 ∈ I := by simpa [p] using I.neg_mem hd
  have hp' : IsUnit (Ideal.Quotient.mk I (p.derivative.eval 0)) := by
    simp [p]
  obtain ⟨z, hz, hz'⟩ := HenselianRing.is_henselian p hm 0 hp hp'
  rw [sub_zero] at hz'
  have he : z^3 - z = d := by
    rw [sub_eq_iff_eq_add', ← sub_eq_zero]
    simpa [p, IsRoot.def] using hz
  refine ⟨z, ⟨he, hz'⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  have hv := Ideal.Quotient.eq_zero_iff_mem.mpr (I.sub_mem hy' hz')
  have hu : IsUnit (1 - (y-z)^2) := unit_lift I _ (by simp [hv])
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  rw [mul_zero, show (1-(y-z)^2)*(y-z) = (y-z)-(y-z)^3 by ring,
    sub_pow_char (p := 3)]
  linear_combination he - hy

variable {S : Type*} [CommRing S] [CharP S 3] (J : Ideal S) [HenselianRing S J]
  (f : R →+* S) (hf : ∀ x ∈ I, f x ∈ J)

include hf
omit [HenselianRing R I] [CharP R 3] in
theorem rho_map (n : ℕ) {η ρ : R} {ρ' : S} (hη : η ∈ I)
    (he : ρ^(3*n+1) = 1 + η) (hr : ρ - 1 ∈ I)
    (he' : ρ'^(3*n+1) = 1 + f η) (hr' : ρ' - 1 ∈ J) : f ρ = ρ' := by
  apply (rho_henselian J n (f η) (hf η hη)).unique _ ⟨he', hr'⟩
  exact ⟨by rw [← map_pow, he, map_add, map_one], by simpa using hf _ hr⟩

omit [HenselianRing R I] [CharP R 3] in
theorem as_map [Nontrivial S] {d z : R} {z' : S} (hd : d ∈ I)
    (he : z^3 - z = d) (hz : z ∈ I)
    (he' : z'^3 - z' = f d) (hz' : z' ∈ J) : f z = z' := by
  apply (as_henselian J (f d) (hf d hd)).unique _ ⟨he', hz'⟩
  exact ⟨by rw [← map_pow, ← map_sub, he], hf _ hz⟩

end Henselian

section Ratios

variable {L : Type*} [Field L] [CharP L 3]

theorem eta_one (b u x : L) (hb : b ≠ 0) (hu : u ≠ 0) :
    b * (u*(1+x))^3 / (b * u^3) - 1 = x^3 := by
  rw [mul_pow, add_pow_char, one_pow]
  field_simp
  ring

theorem eta_two (b u g₀ g₁ x c : L) (hb : b ≠ 0) (hu : u ≠ 0)
    (hg : -g₀ + g₁*u ≠ 0) (hc : c = g₁*u / (-g₀ + g₁*u))
    (hx : 1+c*x ≠ 0) :
    (b * (u*(1+x))^3 / (-g₀ + g₁*(u*(1+x)))) / (b * u^3 / (-g₀ + g₁*u)) - 1 =
      (x^3-c*x) / (1+c*x) := by
  have he : -g₀ + g₁*(u*(1+x)) = (-g₀ + g₁*u)*(1+c*x) := by
    rw [hc]
    field_simp
    ring
  rw [he, mul_pow, add_pow_char, one_pow, div_mul_eq_div_div,
    div_right_comm _ (-g₀+g₁*u) _, div_div_div_cancel_right₀ hg, div_right_comm,
    div_sub_one hx, div_left_inj' hx]
  field_simp
  ring

end Ratios

section Orders

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

private theorem positive {a : WithTop ℤ} {j : ℤ} (hj : 0 < j) {r : ℕ}
    (h : ↑j ≤ r • a) : 0 < a := by
  by_contra! he
  have ht := h.trans (nsmul_le_nsmul_right he r)
  rw [smul_zero, ← WithTop.coe_zero, WithTop.coe_le_coe] at ht
  omega

private theorem ord_unit {x : L} (h : 0 < ord L x) : ord L (1+x) = 0 := by
  have he : ord L 1 < ord L x := by rwa [ord_one]
  rw [ord_add_eq_min L he.ne, min_eq_left he.le, ord_one]

theorem c_bound (M : ℤ) (hM : 0 < M) (u g₀ g₁ : L)
    (hu : ↑M ≤ 2 • ord L u) (hg₀ : ord L g₀ = 0) (hg₁ : 0 ≤ ord L g₁) :
    -g₀ + g₁*u ≠ 0 ∧ ↑M ≤ 2 • ord L (g₁*u / (-g₀ + g₁*u)) := by
  have hs : ord L u ≤ ord L (g₁*u) := by
    rw [ord_mul]
    exact le_add_of_nonneg_left hg₁
  have hlt : ord L (-g₀) < ord L (g₁*u) := by
    rw [ord_neg, hg₀]
    exact (positive hM hu).trans_le hs
  have he : ord L (-g₀ + g₁*u) = 0 := by
    rw [ord_add_eq_min L hlt.ne, min_eq_left hlt.le, ord_neg, hg₀]
  refine ⟨(ord_ne_top_iff L).mp (by rw [he]; simp), ?_⟩
  rw [ord_div, he, sub_zero]
  exact hu.trans (nsmul_le_nsmul_right hs _)

theorem eta_one_bound (M : ℤ) (x : L) (hx : ↑(2*M) ≤ 9 • ord L x) :
    ↑(2*M) ≤ 3 • ord L (x^3) := by
  rw [ord_pow, smul_smul]
  exact hx

theorem eta_two_bound (M : ℤ) (hM : 0 < M) (x c : L)
    (hx : ↑(2*M) ≤ 9 • ord L x) (hc : ↑M ≤ 2 • ord L c) :
    ord L (1+c*x) = 0 ∧ 1+c*x ≠ 0 ∧ ↑(2*M) ≤ 3 • ord L ((x^3-c*x)/(1+c*x)) := by
  have hcx : 0 < ord L (c*x) := by
    rw [ord_mul]
    exact (positive hM hc).trans_le (le_add_of_nonneg_right (positive (by omega) hx).le)
  have he := ord_unit hcx
  refine ⟨he, (ord_ne_top_iff L).mp (by rw [he]; simp), ?_⟩
  rw [ord_div, he, sub_zero]
  apply le_trans _ (nsmul_le_nsmul_right (ord_sub L _ _) 3)
  rcases le_total (ord L (x^3)) (ord L (c*x)) with h|h
  · rw [min_eq_left h]
    exact eta_one_bound M x hx
  rw [min_eq_right h, ord_mul]
  by_cases hx' : ord L x = ⊤
  · simp [hx', show 3 = Nat.succ 2 by rfl, succ_nsmul]
  by_cases hc' : ord L c = ⊤
  · simp [hc', show 3 = Nat.succ 2 by rfl, succ_nsmul]
  obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp hx'
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hc'
  rw [← hi, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hx
  rw [← hj, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hc
  rw [← hi, ← hj, ← WithTop.coe_add, ← WithTop.coe_nsmul,
    WithTop.coe_le_coe, nsmul_eq_mul]
  omega

private theorem integral {x : L} (hx : 0 ≤ ord L x) : x ∈ ringOfIntegers L :=
  (mem_lattice_zero_iff L).mp ((mem_lattice L).mpr hx)

private theorem mod_ideal (x : ringOfIntegers L) :
    x ∈ IsLocalRing.maximalIdeal (ringOfIntegers L) ↔ 0 < ord L (x : L) := by
  rw [← mem_lattice_one_iff_mem_maximalIdeal, mem_lattice]
  by_cases h : ord L (x : L) = ⊤
  · rw [h]
    exact iff_of_true le_top (WithTop.coe_lt_top 0)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← hv, ← WithTop.coe_zero, WithTop.coe_lt_coe, WithTop.coe_le_coe]
  omega

private theorem integer_henselian (L : Type*) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] :
    HenselianRing (ringOfIntegers L) (IsLocalRing.maximalIdeal (ringOfIntegers L)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace L
  letI := isUniformAddGroup_of_addCommGroup (G := L)
  infer_instance

variable [CharP L 3]

theorem rho_unique (n : ℕ) (η : L) (hη : 0 < ord L η) :
    ∃! ρ : L, ρ^(3*n+1) = 1+η ∧ 0 < ord L (ρ-1) := by
  letI := integer_henselian L
  let e : ringOfIntegers L := ⟨η, integral hη.le⟩
  have hs := rho_henselian _ n e ((mod_ideal e).mpr hη)
  obtain ⟨ρ, he, hr⟩ := hs.exists
  refine ⟨ρ, ⟨?_, (mod_ideal _).mp hr⟩, ?_⟩
  · exact congrArg (fun y : ringOfIntegers L => (y : L)) he
  rintro r ⟨hr', he'⟩
  have hru : ord L r = 0 := by simpa using ord_unit he'
  let r' : ringOfIntegers L := ⟨r, integral hru.ge⟩
  have heq : r' = ρ := hs.unique ⟨Subtype.ext hr', (mod_ideal _).mpr he'⟩ ⟨he, hr⟩
  exact congrArg (fun y : ringOfIntegers L => (y : L)) heq

theorem as_unique (d : L) (hd : 0 < ord L d) :
    ∃! z : L, z^3-z = d ∧ 0 < ord L z := by
  letI := integer_henselian L
  let e : ringOfIntegers L := ⟨d, integral hd.le⟩
  have hs := as_henselian _ e ((mod_ideal e).mpr hd)
  obtain ⟨z, he, hz⟩ := hs.exists
  refine ⟨z, ⟨?_, (mod_ideal _).mp hz⟩, ?_⟩
  · exact congrArg (fun y : ringOfIntegers L => (y : L)) he
  rintro w ⟨hw, hw'⟩
  let w' : ringOfIntegers L := ⟨w, integral hw'.le⟩
  have heq : w' = z := hs.unique ⟨Subtype.ext hw, (mod_ideal _).mpr hw'⟩ ⟨he, hz⟩
  exact congrArg (fun y : ringOfIntegers L => (y : L)) heq

omit [CharP L 3] in
theorem pow_order (n : ℕ) (ρ : L) (hρ : 0 < ord L (ρ-1)) :
    ord L (ρ-1) ≤ ord L (ρ^n-1) := by
  have hu : ord L ρ = 0 := by simpa using ord_unit hρ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ρ^(n+1)-1 = (ρ^n-1)*ρ+(ρ-1) by ring]
    apply le_trans _ (ord_add L _ _)
    rw [ord_mul, hu, add_zero]
    exact le_min ih le_rfl

theorem rho_order (n : ℕ) (η ρ : L) (he : ρ^(3*n+1) = 1+η)
    (hρ : 0 < ord L (ρ-1)) : ord L (ρ-1) = ord L η := by
  by_cases h : ρ = 1
  · rw [h, one_pow] at he
    rw [h, sub_self, show η = 0 by simpa using he.symm]
  have hn := (ord_ne_top_iff L).mpr (sub_ne_zero.mpr h)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hn
  have hlt : ord L (ρ-1) < ord L (ρ*(ρ^n-1)^3) := by
    have hu : ord L ρ = 0 := by simpa using ord_unit hρ
    rw [ord_mul, hu, zero_add, ord_pow]
    apply lt_of_lt_of_le _ (nsmul_le_nsmul_right (pow_order n ρ hρ) 3)
    rw [← hv, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hρ
    rw [← hv, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul]
    omega
  have heq : η = (ρ-1) + ρ*(ρ^n-1)^3 := by rw [← rho_identity, he]; ring
  rw [heq, ord_add_eq_min L hlt.ne, min_eq_left hlt.le]

theorem phase_bound (M : ℤ) (n : ℕ) (η β ρ : L)
    (hη : ↑(2*M) ≤ 3 • ord L η) (hβ : ord L β = ↑(-M))
    (he : ρ^(3*n+1) = 1+η) (hρ : 0 < ord L (ρ-1)) :
    ↑(2*M) ≤ 3 • ord L (ρ^n-1) ∧ ↑M ≤ ord L (β*(ρ^(3*n+1)-ρ)) := by
  rw [← rho_order n η ρ he hρ] at hη
  have h := hη.trans (nsmul_le_nsmul_right (pow_order n ρ hρ) 3)
  have hu : ord L ρ = 0 := by simpa using ord_unit hρ
  refine ⟨h, ?_⟩
  rw [rho_identity, ord_mul, ord_mul, hu, zero_add, ord_pow, hβ]
  calc
    (M : WithTop ℤ) = ↑(-M) + ↑(2*M) := by rw [← WithTop.coe_add]; congr 1; ring
    _ ≤ _ := add_le_add le_rfl h

/-- Simultaneous selection of the tame branch and the translation vanishing
on the special fibre. The two uniqueness statements concern the original
equations with their prescribed reductions. -/
theorem branch (M : ℤ) (hM : 0 < M) (n : ℕ) (η β : L)
    (hη : ↑(2*M) ≤ 3 • ord L η) (hβ : ord L β = ↑(-M)) :
    ∃ ρ : L, ρ^(3*n+1) = 1+η ∧ 0 < ord L (ρ-1) ∧
      (∀ r : L, r^(3*n+1) = 1+η → 0 < ord L (r-1) → r = ρ) ∧
      ord L (ρ-1) = ord L η ∧ ↑(2*M) ≤ 3 • ord L (ρ^n-1) ∧
      ↑M ≤ ord L (β*(ρ^(3*n+1)-ρ)) ∧
      ∃! z : L, z^3-z = β*(ρ^(3*n+1)-ρ) ∧ 0 < ord L z := by
  obtain ⟨ρ, ⟨he,hρ⟩, hu⟩ := rho_unique n η (positive (by omega) hη)
  obtain ⟨hn, hd⟩ := phase_bound M n η β ρ hη hβ he hρ
  exact ⟨ρ, he, hρ, fun r hr hr' => hu r ⟨hr,hr'⟩, rho_order n η ρ he hρ,
    hn, hd, as_unique _ (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hM) hd)⟩

/-- A field map preserving positive order preserves the pair of chosen roots. -/
theorem branch_map {L' : Type*} [Field L'] [CharP L' 3] [ValuativeRel L']
    [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
    (f : L →+* L') (hf : ∀ y, 0 < ord L y → 0 < ord L' (f y))
    (n : ℕ) (β η ρ z : L) (ρ' z' : L')
    (he : ρ^(3*n+1) = 1+η) (hr : 0 < ord L (ρ-1))
    (hd : z^3-z = β*(ρ^(3*n+1)-ρ)) (hz : 0 < ord L z)
    (he' : ρ'^(3*n+1) = 1+f η) (hr' : 0 < ord L' (ρ'-1))
    (hd' : z'^3-z' = f β*(ρ'^(3*n+1)-ρ')) (hz' : 0 < ord L' z') :
    f ρ = ρ' ∧ f z = z' := by
  have hη : 0 < ord L η := by rwa [← rho_order n η ρ he hr]
  have hρ := (rho_unique n (f η) (hf η hη)).unique
    (y₁ := f ρ) ⟨by rw [← map_pow, he, map_add, map_one], by simpa using hf _ hr⟩
    ⟨he', hr'⟩
  have hpos : 0 < ord L (z^3-z) := by
    apply lt_of_lt_of_le _ (ord_sub L _ _)
    rw [ord_pow]
    exact lt_min (lt_of_lt_of_le hz (by
      simpa using nsmul_le_nsmul_left hz.le (show 1 ≤ (3 : ℕ) by decide))) hz
  refine ⟨hρ, (as_unique _ (hf _ hpos)).unique ⟨?_, hf _ hz⟩ ⟨?_, hz'⟩⟩
  · rw [map_sub, map_pow]
  · rw [hd, map_mul, map_sub, map_pow, hρ, hd']

end Orders

end GL3LLC.Fourier.TameBranch
