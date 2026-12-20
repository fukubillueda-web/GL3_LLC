import GL3LLC.MixedStrictStationaryQC
import GL3LLC.StationaryQuadraticConductor

/-!
# Quadratic linearization for the twisting character

At depth j = floor(d/3)+1 the quadratic truncations of exponential and
logarithm are inverse modulo depth d+1. Finite additive duality supplies
the coefficient, whose exact valuation follows from the conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicTwistLinearizer

open MixedStrictStationaryQC

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem half_sq_mem (h2 : ord F (2 : F) = 0) {i : ℤ} {x : F}
    (hx : x ∈ lattice F i) : x ^ 2 / 2 ∈ lattice F (i + i) := by
  have hinv : (2 : F)⁻¹ ∈ lattice F 0 := by rw [mem_lattice, ord_inv, h2]; simp
  simpa only [pow_two, div_eq_mul_inv, add_zero] using
    mul_mem_lattice F (mul_mem_lattice F hx hx) hinv

private theorem exp_mem (h2 : ord F (2 : F) = 0) {i : ℤ} (hi : 0 ≤ i)
    {x : F} (hx : x ∈ lattice F i) : x + x ^ 2 / 2 ∈ lattice F i :=
  add_mem_lattice F hx (lattice_antitone F (by omega) (half_sq_mem F h2 hx))

private theorem log_mem (h2 : ord F (2 : F) = 0) {i : ℤ} (hi : 0 ≤ i)
    {x : F} (hx : x ∈ lattice F i) : x - x ^ 2 / 2 ∈ lattice F i :=
  sub_mem_lattice F hx (lattice_antitone F (by omega) (half_sq_mem F h2 hx))

private theorem exp_mul_error (h2 : ord F (2 : F) = 0) {i n : ℤ}
    (hi : 0 ≤ i) (hn : n ≤ 3 * i) {x y : F}
    (hx : x ∈ lattice F i) (hy : y ∈ lattice F i) :
    1 + (x + y + (x + y) ^ 2 / 2) -
      (1 + (x + x ^ 2 / 2)) * (1 + (y + y ^ 2 / 2)) ∈ lattice F n := by
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h2])
  rw [show 1 + (x + y + (x + y) ^ 2 / 2) -
      (1 + (x + x ^ 2 / 2)) * (1 + (y + y ^ 2 / 2)) =
      -(x ^ 2 / 2 * (y + y ^ 2 / 2) + x * (y ^ 2 / 2)) by field_simp; ring]
  apply neg_mem
  exact add_mem_lattice F
    (lattice_antitone F (by omega)
      (mul_mem_lattice F (half_sq_mem F h2 hx) (exp_mem F h2 hi hy)))
    (lattice_antitone F (by omega) (mul_mem_lattice F hx (half_sq_mem F h2 hy)))

private theorem exp_log_error (h2 : ord F (2 : F) = 0) {i n : ℤ}
    (hi : 0 ≤ i) (hn : n ≤ 3 * i) {x : F} (hx : x ∈ lattice F i) :
    (x - x ^ 2 / 2) + (x - x ^ 2 / 2) ^ 2 / 2 - x ∈ lattice F n := by
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h2])
  rw [show (x - x ^ 2 / 2) + (x - x ^ 2 / 2) ^ 2 / 2 - x =
      (x ^ 2 / 2) ^ 2 / 2 - x * (x ^ 2 / 2) by field_simp; ring]
  have hx2 := half_sq_mem F h2 hx
  exact sub_mem_lattice F (lattice_antitone F (by omega) (half_sq_mem F h2 hx2))
    (lattice_antitone F (by omega) (mul_mem_lattice F hx hx2))

private theorem character_congr (nu : LocalQuasiCharData F)
    (u v : Fˣ) (hu : u ∈ unitGroup F) (hv : v ∈ unitGroup F)
    (h : (u : F) - (v : F) ∈ lattice F (nu.conductor : ℤ)) :
    nu.character u = nu.character v := by
  have hd := (div_mem_unitFiltration_iff_congruentAtDepth F nu.conductor u v hu hv).2
    ((congruentAtDepth_iff_sub_mem_lattice F _ _ _).2 h)
  have hval := nu.isConductor.trivial _ hd
  rwa [map_div, div_eq_one] at hval

private theorem dual_phase (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (j n : ℤ) (hjn : j ≤ n)
    (p : F → ℂˣ) (hzero : p 0 = 1)
    (hadd : ∀ x y : F, x ∈ lattice F j → y ∈ lattice F j → p (x + y) = p x * p y)
    (htriv : ∀ z : F, z ∈ lattice F n → p z = 1) :
    ∃ c : F, c ∈ lattice F (1 - n) ∧ ∀ x : F, x ∈ lattice F j →
      p x = psi.character (c * x) := by
  have hΓ : ord F (1 : F) = ((1 + psi.conductor : ℤ) : WithTop ℤ) := by simp [hpsi]
  let Φ := phaseQuotientAddChar F hjn p hzero hadd htriv
  let e := lamprechtPairingLeftEquiv F psi hjn (1 : Fˣ) hΓ
  obtain ⟨c, hc⟩ := latticeQuotientMk_surjective F (sub_le_sub_left hjn 1) (e.symm Φ)
  refine ⟨(c : F), c.property, ?_⟩
  intro x hx
  have he : e (latticeQuotientMk F (sub_le_sub_left hjn 1) c) = Φ := by
    rw [hc, AddEquiv.apply_symm_apply]
  have hev := congrArg (fun χ : AddChar (LatticeQuotient F j n hjn) ℂ =>
    χ (latticeQuotientMk F hjn ⟨x, hx⟩)) he
  rw [lamprechtPairingLeftEquiv_apply, lamprechtPairingLeft_apply,
    lamprechtPairing_mk_mk, phaseQuotientAddChar_apply_mk] at hev
  apply Units.ext
  simpa only [Units.val_one, div_one] using hev.symm

/-- The full quadratic formula at depth floor(d/3)+1 for a character
of exact conductor d+1, d positive. -/
theorem exists_wild_coefficient
    (hchar : residueCharacteristic F = 3)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (nu : LocalQuasiCharData F) (d : ℕ) (hd : 0 < d)
    (hnu : nu.conductor = d + 1) :
    ∃ c : F, ord F c = ((-(d : ℤ)) : WithTop ℤ) ∧
      ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
        nu.character u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)) := by
  classical
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  let j := d / 3 + 1
  have hj : j ≤ d := by dsimp [j]; omega
  have hj0 : 0 ≤ (j : ℤ) := by omega
  have hn : (nu.conductor : ℤ) ≤ 3 * (j : ℤ) := by dsimp [j]; omega
  let expU (x : F) (hx : x ∈ lattice F (j : ℤ)) : Fˣ :=
    principalUnitOf F (d / 3) (x + x ^ 2 / 2) (exp_mem F h2 hj0 hx)
  have hU (x : F) (hx : x ∈ lattice F (j : ℤ)) : expU x hx ∈ unitGroup F :=
    unitFiltration_le_unitGroup F j (principalUnitOf_mem F (d / 3) _ _)
  let phase : F → ℂˣ := fun x =>
    if hx : x ∈ lattice F (j : ℤ) then nu.character (expU x hx) else 1
  have hp (x : F) (hx : x ∈ lattice F (j : ℤ)) :
      phase x = nu.character (expU x hx) := dif_pos hx
  have htriv (x : F) (hx : x ∈ lattice F (nu.conductor : ℤ)) : phase x = 1 := by
    have hxj := lattice_antitone F (show (j : ℤ) ≤ nu.conductor by omega) hx
    rw [hp x hxj]
    apply nu.isConductor.trivial
    rw [hnu, mem_unitFiltration_succ_iff_sub_mem_lattice]
    change 1 + (x + x ^ 2 / 2) - 1 ∈ _
    rw [add_sub_cancel_left, ← hnu]
    exact exp_mem F h2 (by omega) hx
  have hadd (x y : F) (hx : x ∈ lattice F (j : ℤ)) (hy : y ∈ lattice F (j : ℤ)) :
      phase (x + y) = phase x * phase y := by
    rw [hp _ (add_mem_lattice F hx hy), hp _ hx, hp _ hy, ← map_mul]
    exact character_congr F nu _ _ (hU _ (add_mem_lattice F hx hy))
      ((unitGroup F).mul_mem (hU x hx) (hU y hy)) (exp_mul_error F h2 hj0 hn hx hy)
  obtain ⟨c, hc, hcval⟩ := dual_phase F psi hpsi (j : ℤ) (nu.conductor : ℤ)
    (by omega) phase (htriv 0 (zero_mem _)) hadd htriv
  have hformula (u : Fˣ) (hu : u ∈ unitFiltration F j) :
      nu.character u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)) := by
    let x := (u : F) - 1
    have hx : x ∈ lattice F (j : ℤ) :=
      StationaryQuadraticConductor.unit_displacement_mem F (by dsimp [j]; omega) hu
    have hlog := log_mem F h2 hj0 hx
    rw [← hcval _ hlog, hp _ hlog]
    symm
    apply character_congr F nu _ _ (hU _ hlog) (unitFiltration_le_unitGroup F j hu)
    change 1 + (x - x ^ 2 / 2 + (x - x ^ 2 / 2) ^ 2 / 2) - (u : F) ∈ _
    rw [show 1 + (x - x ^ 2 / 2 + (x - x ^ 2 / 2) ^ 2 / 2) - (u : F) =
      (x - x ^ 2 / 2) + (x - x ^ 2 / 2) ^ 2 / 2 - x by dsimp [x]; ring]
    exact exp_log_error F h2 hj0 hn hx
  refine ⟨c, (mem_lattice_and_not_mem_succ_iff F (n := -(d : ℤ))).mp ⟨?_, ?_⟩, hformula⟩
  · rwa [show -(d : ℤ) = 1 - (nu.conductor : ℤ) by omega]
  · intro hcdeep
    obtain ⟨u, hu, hne⟩ := nu.isConductor.exists_ne_one_of_lt (r := d) (by omega)
    apply hne
    rw [hformula u (unitFiltration_antitone F hj hu)]
    apply psi.isConductor.trivial
    have hx := StationaryQuadraticConductor.unit_displacement_mem F hd hu
    exact lattice_antitone F (by omega)
      (mul_mem_lattice F hcdeep (log_mem F h2 (by omega) hx))

/-- The coefficient choice in cubic stationary summation, for an arbitrary
actual quasi-character, using Swan conductor conductor-minus-one. -/
theorem exists_coefficient
    (hchar : residueCharacteristic F = 3)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (nu : LocalQuasiCharData F) (d : ℕ) (hd : nu.conductor - 1 = d) :
    ∃ c : F, ((d = 0 ∧ c = 0) ∨
        (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) ∧
      ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
        nu.character u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)) := by
  by_cases htame : d = 0
  · rw [htame] at hd ⊢
    refine ⟨0, Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro u hu
    have ht := (nu.trivialOnUnitFiltration_iff 1).2 (by omega) u hu
    simpa using ht
  · obtain ⟨c, hc, hformula⟩ := exists_wild_coefficient F hchar psi hpsi nu d
      (by omega) (by omega)
    exact ⟨c, Or.inr ⟨by omega, hc⟩, hformula⟩

end GL3LLC.CubicTwistLinearizer
