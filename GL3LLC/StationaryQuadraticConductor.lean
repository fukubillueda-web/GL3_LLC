import LanglandsFirstMainLemma.Basic.CharacterConductors
import Mathlib.Tactic

/-!
# Exact conductor and half-depth linearization from a quadratic coefficient

The conductor of the actual twisted character is recovered from its
quadratic formula and the exact order of its coefficient. No conductor
claim about that character is assumed.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryQuadraticConductor

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem unit_displacement_mem {r : ℕ} (hr : 0 < r)
    {u : Fˣ} (hu : u ∈ unitFiltration F r) :
    (u : F) - 1 ∈ lattice F (r : ℤ) := by
  cases r with
  | zero => omega
  | succ r => exact (mem_unitFiltration_succ_iff_sub_mem_lattice F r u).1 hu

/-- At half the multiplicative conductor, the quadratic term is in the
additive character's kernel. -/
theorem quadratic_phase_eq_linear
    (psi : ContinuousAddChar F) (c : ℤ) (hpsi : IsAdditiveConductor F psi c)
    (q r : ℕ) (hrq : q ≤ 2 * r)
    (b : F) (hb : ord F b = ((-((q : ℤ) + c)) : WithTop ℤ))
    (h2 : ord F (2 : F) = 0) (x : F) (hx : x ∈ lattice F (r : ℤ)) :
    psi (b * (x - x ^ 2 / 2)) = psi (b * x) := by
  have hbmem : b ∈ lattice F (-((q : ℤ) + c)) := by rw [mem_lattice, hb]; simp
  have hinv2 : (2 : F)⁻¹ ∈ lattice F 0 := by rw [mem_lattice, ord_inv, h2]; simp
  have hx2 : x ^ 2 / (2 : F) ∈ lattice F (2 * (r : ℤ)) := by
    simpa only [pow_two, div_eq_mul_inv, zero_add, add_zero, two_mul] using
      mul_mem_lattice F (mul_mem_lattice F hx hx) hinv2
  have herr : psi (b * (x ^ 2 / 2)) = 1 := by
    apply hpsi.trivial
    apply lattice_antitone F (show -c ≤ -((q : ℤ) + c) + 2 * (r : ℤ) by omega)
    exact mul_mem_lattice F hbmem hx2
  have hsum : b * (x - x ^ 2 / 2) + b * (x ^ 2 / 2) = b * x := by ring
  have h := congrArg psi hsum
  rwa [ContinuousAddChar.map_add_eq_mul, herr, mul_one] at h

/-- An actual quadratic character formula restricts to the expected linear
formula on every sufficiently deep positive unit layer. -/
theorem quadratic_linearization_restrict
    (theta : ContinuousQuasiChar F) (psi : ContinuousAddChar F)
    (c : ℤ) (hpsi : IsAdditiveConductor F psi c)
    (q j r : ℕ) (hjr : j ≤ r) (hr : 0 < r) (hrq : q ≤ 2 * r)
    (b : F) (hb : ord F b = ((-((q : ℤ) + c)) : WithTop ℤ))
    (h2 : ord F (2 : F) = 0)
    (hquad : ∀ u : Fˣ, u ∈ unitFiltration F j →
      theta u = psi (b * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) :
    ∀ u : Fˣ, u ∈ unitFiltration F r → theta u = psi (b * ((u : F) - 1)) := by
  intro u hu
  rw [hquad u (unitFiltration_antitone F hjr hu)]
  exact quadratic_phase_eq_linear F psi c hpsi q r hrq b hb h2 _
    (unit_displacement_mem F hr hu)

/-- The nonzero coefficient gives the exact conductor, by testing the two
adjacent actual unit-filtration groups. -/
theorem conductor_of_quadratic_linearization
    (theta : ContinuousQuasiChar F) (psi : ContinuousAddChar F)
    (c : ℤ) (hpsi : IsAdditiveConductor F psi c)
    (n j : ℕ) (hn : 0 < n) (hjn : j ≤ n)
    (b : F) (hb : ord F b = ((-(((n + 1 : ℕ) : ℤ) + c)) : WithTop ℤ))
    (h2 : ord F (2 : F) = 0)
    (hquad : ∀ u : Fˣ, u ∈ unitFiltration F j →
      theta u = psi (b * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) :
    IsMultiplicativeConductor F theta (n + 1) := by
  have hlin := quadratic_linearization_restrict F theta psi c hpsi
    (n + 1) j n hjn hn (by omega) b hb h2 hquad
  have hbmem : b ∈ lattice F (-(((n + 1 : ℕ) : ℤ) + c)) := by
    rw [mem_lattice, hb]
    simp
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro u hu
    rw [hlin u (unitFiltration_antitone F (Nat.le_succ n) hu)]
    apply hpsi.trivial
    have hx := (mem_unitFiltration_succ_iff_sub_mem_lattice F n u).1 hu
    convert mul_mem_lattice F hbmem hx using 1
    congr 1
    omega
  · obtain ⟨y, hy, hne⟩ := hpsi.exists_ne_one_of_lt (r := -c - 1) (by omega)
    have hb0 : b ≠ 0 := (ord_ne_top_iff F).1 (by rw [hb]; simp)
    have hinv : b⁻¹ ∈ lattice F (((n + 1 : ℕ) : ℤ) + c) := by
      rw [mem_lattice, ord_inv, hb]
      simp
    have hx : b⁻¹ * y ∈ lattice F (n : ℤ) := by
      convert mul_mem_lattice F hinv hy using 1
      congr 1
      omega
    cases n with
    | zero => omega
    | succ k =>
      let u : Fˣ := principalUnitOf F k (b⁻¹ * y) hx
      have hu : u ∈ unitFiltration F (k + 1) := principalUnitOf_mem F k _ hx
      intro htriv
      have hvalue := (hlin u hu).symm.trans (htriv u hu)
      have hprod : b * ((u : F) - 1) = y := by simp [u, hb0]
      rw [hprod] at hvalue
      exact hne hvalue

end GL3LLC.StationaryQuadraticConductor

#print axioms GL3LLC.StationaryQuadraticConductor.conductor_of_quadratic_linearization
