import GL3LLC.WittReciprocity
import GL3LLC.LaurentArtinSchreier
import GL3LLC.FourierAdaptedConductor

/-!
# From quadratic exponential evaluation to unit values and conductors

A principal square root inverts the truncated exponential at every
positive depth. The inverse agrees with the quadratic logarithm to
depth 3r. The bound on the Witt differential therefore gives both
the quadratic unit formula and the conductor bound. A leading pole
of order N+1 makes the conductor bound exact for N positive.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open Fourier CubicResidueData ResidualCharThree

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

/-- Evaluation on the truncated exponential at depths greater than N/3. -/
def ExpEvaluation (a : Vector k n) (N : ℕ) : Prop :=
  ∀ (r : ℕ), N < 3*r → ∀ x ∈ lattice k⸨X⸩ (r:ℤ), ∀ u : k⸨X⸩ˣ,
    (u : k⸨X⸩) = 1 + x + x^2 / 2 →
    character a u = (laurentPsi k).character (-(HahnSeries.single 1 1 * D a * x))

private theorem two_order : ord k⸨X⸩ (2 : k⸨X⸩) = 0 := by
  have h : residueCharacteristic k⸨X⸩ = 3 := ringChar.eq _ 3
  simpa using ord_natCast_eq_zero_of_lt_residueCharacteristic k⸨X⸩
    (show 0 < 2 by decide) (by omega)

private theorem half_mem {d : ℤ} {z : k⸨X⸩} (hz : z ∈ lattice k⸨X⸩ d) :
    z / 2 ∈ lattice k⸨X⸩ d := by
  rw [div_mem_lattice_iff _ _ _ 0 d two_order, zero_add]
  exact hz

/-- Invert the truncated exponential by taking the principal square root
of 1+2x. The resulting argument equals the truncated logarithm modulo
the layer of depth 3r. -/
theorem exp_argument (r : ℕ) (hr : 0 < r) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (r:ℤ)) :
    ∃ y ∈ lattice k⸨X⸩ (r:ℤ), 1 + x = 1 + y + y^2 / 2 ∧
      y - (x - x^2 / 2) ∈ lattice k⸨X⸩ (3*(r:ℤ)) := by
  have hc : residueCharacteristic k⸨X⸩ = 3 := ringChar.eq _ 3
  have h2 : (2 : k⸨X⸩) ≠ 0 := (ord_ne_top_iff _).mp (by rw [two_order]; simp)
  have ht : 2*x ∈ lattice k⸨X⸩ (r:ℤ) := by
    rw [two_mul]
    exact add_mem_lattice _ hx hx
  let t : ringOfIntegers k⸨X⸩ := ⟨1+2*x, (mem_lattice_zero_iff _).mp
    (add_mem_lattice _ (by rw [mem_lattice, ord_one]; simp) (lattice_antitone _ (by omega) ht))⟩
  obtain ⟨z,hz,hy,_⟩ := StrictBetaNormalization.principal_root k⸨X⸩ hc 2 (by decide) t (r:ℤ)
    (by omega) (by change 1+2*x-1 ∈ _; rwa [add_sub_cancel_left])
  let y := (z : k⸨X⸩) - 1
  have he : x-y = y^2/2 := by
    change (z : k⸨X⸩)^2 = 1+2*x at hz
    apply (eq_div_iff h2).mpr
    unfold y
    linear_combination -hz
  refine ⟨y,hy,by rw [← he]; ring,?_⟩
  have hd : x-y ∈ lattice k⸨X⸩ ((r:ℤ)+r) := by
    rw [he,sq]
    exact half_mem (mul_mem_lattice _ hy hy)
  rw [show y - (x - x^2 / 2) = (x-y)*(x+y)/2 by
    linear_combination -he, show 3*(r:ℤ) = r+r+(r:ℤ) by ring]
  exact half_mem (mul_mem_lattice _ hd (add_mem_lattice _ hx hy))

variable (a : Vector k n) (N : ℕ) (hf : Fil N a) (hE : ExpEvaluation a N)

omit [CharP k 3] in
include hf in
theorem log_derivative_mem :
    HahnSeries.single 1 1 * D a ∈ lattice k⸨X⸩ (-(N:ℤ)) := by
  rw [laurent_mem_lattice_iff]
  intro j hj
  rw [HahnSeries.coeff_single_mul, one_mul]
  exact D_coeff_zero N a hf _ (by omega)

include hf

private theorem phase_eq {x y : k⸨X⸩} (h : x-y ∈ lattice k⸨X⸩ ((N:ℤ)+1)) :
    (laurentPsi k).character (-(HahnSeries.single 1 1 * D a * x)) =
    (laurentPsi k).character (-(HahnSeries.single 1 1 * D a * y)) := by
  have hz := coeff_zero_of_mem_lattice k (mul_mem_lattice _ (log_derivative_mem a N hf) h)
    (show (0 : ℤ) < -(N:ℤ) + ((N:ℤ)+1) by omega)
  rw [mul_sub, HahnSeries.coeff_sub, sub_eq_zero] at hz
  rw [laurentPsi_units, laurentPsi_units, HahnSeries.coeff_neg, HahnSeries.coeff_neg, hz]

include hE

/-- The unit formula follows from the exponential evaluation alone. -/
theorem unit_log (r : ℕ) (hr : N < 3*r) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (r:ℤ))
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    character a u = (laurentPsi k).character (-(HahnSeries.single 1 1 * D a * (x-x^2/2))) := by
  obtain ⟨y,hy,he,hclose⟩ := exp_argument r (by omega) x hx
  rw [hE r hr y hy u (hu.trans he)]
  exact phase_eq a N hf (lattice_antitone _ (by omega) hclose)

theorem unit_linear (r : ℕ) (hr : N < 2*r) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (r:ℤ))
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    character a u = (laurentPsi k).character (-(HahnSeries.single 1 1 * D a * x)) := by
  rw [unit_log a N hf hE r (by omega) x hx u hu]
  apply phase_eq a N hf
  rw [sub_right_comm, sub_self, zero_sub, sq]
  exact neg_mem_lattice _ (lattice_antitone _ (by omega) (half_mem (mul_mem_lattice _ hx hx)))

omit hE hf in
/-- The Swan upper bound requires no additional filtration theorem. -/
theorem ExpEvaluation.trivial {a : Vector k n} {N : ℕ} (he : ExpEvaluation a N)
    (ha : Fil N a) : QuasiCharTrivialOnUnitFiltration k⸨X⸩ (character a) (N+1) := by
  intro u hu
  have hx := (mem_unitFiltration_succ_iff_sub_mem_lattice _ _ _).mp hu
  rw [unit_linear a N ha he (N+1) (by omega) _ hx u (add_sub_cancel 1 (u : k⸨X⸩)).symm]
  exact ((laurentPsi k).trivialOnLattice_iff _).mpr (by rw [laurentPsi_conductor]; omega) _
    (neg_mem_lattice _ (mul_mem_lattice _ (log_derivative_mem a N ha) hx))

theorem unit_leading (hN : 0 < N) (c : k) (u : k⸨X⸩ˣ)
    (hu : (u : k⸨X⸩) = 1 + HahnSeries.single (N:ℤ) c) :
    character a u = absoluteTraceAddCharThreeUnits k standardPsi0
      (-((D a).coeff (-(N:ℤ)-1) * c)) := by
  rw [unit_linear a N hf hE N (by omega) _ (laurent_single_mem k _ c) u hu,
    laurentPsi_units, HahnSeries.coeff_neg, HahnSeries.coeff_mul_single,
    HahnSeries.coeff_single_mul, zero_sub, one_mul]

/-- The coefficient of degree -N-1 in the Witt differential detects
the last nontrivial principal-unit layer. -/
theorem character_conductor (hN : 0 < N) (hD : D a ≠ 0)
    (ho : (D a).order = -(N:ℤ)-1) :
    IsMultiplicativeConductor k⸨X⸩ (character a) (N+1) := by
  apply IsMultiplicativeConductor.of_succ_boundary (hE.trivial hf)
  intro hvan
  letI := ZMod.algebra k 3
  obtain ⟨b, hb⟩ := Algebra.trace_surjective (ZMod 3) k 1
  have hn : (D a).coeff (-(N:ℤ)-1) ≠ 0 := by
    rw [← ho]
    exact mt HahnSeries.coeff_order_eq_zero.mp hD
  let c := -b / (D a).coeff (-(N:ℤ)-1)
  let u := positiveUnitOfLattice k⸨X⸩ hN ⟨_, laurent_single_mem k N c⟩
  have h := hvan u.val u.property
  rw [unit_leading a N hf hE hN c u.val (coe_positiveUnitOfLattice _ _ _),
    show (D a).coeff (-(N:ℤ)-1) * c = -b from mul_div_cancel₀ _ hn, neg_neg] at h
  have hh : ZMod.stdAddChar (Algebra.trace (ZMod 3) k b) = 1 := congrArg Units.val h
  rw [hb, ← (ZMod.stdAddChar (N := 3)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at hh
  exact one_ne_zero hh

variable (χ : ContinuousQuasiChar k⸨X⸩)
  (ht : QuasiCharTrivialOnUnitFiltration k⸨X⸩ (χ * (character a)⁻¹) 1)

include ht

omit hf hE in
private theorem tame_eq (u : k⸨X⸩ˣ) (hu : u ∈ unitFiltration k⸨X⸩ 1) :
    χ u = character a u :=
  mul_inv_eq_one.mp (ht u hu)

/-- The quadratic phase is unchanged by multiplication by a tame character. -/
theorem tame_unit_log (r : ℕ) (hr : N < 3*r) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (r:ℤ))
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    χ u = (laurentPsi k).character (-(HahnSeries.single 1 1 * D a * (x-x^2/2))) := by
  refine (tame_eq a χ ht u ?_).trans (unit_log a N hf hE r hr x hx u hu)
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hu, add_sub_cancel_left]
  exact lattice_antitone _ (by omega) hx

/-- The residue expression in the normalization of the Fourier kernel. -/
theorem tame_unit_exp (r : ℕ) (hr : N < 3*r) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (r:ℤ))
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    (χ u : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (absoluteTraceThree k (LaurentSupport.residue
        (-D a * (x - x^2/2)))).val / 3) := by
  rw [tame_unit_log a N hf hE χ ht r hr x hx u hu, laurentPsi_exp,
    mul_assoc (HahnSeries.single (1:ℤ) (1:k)), ← mul_neg, ← neg_mul,
    HahnSeries.coeff_single_mul, one_mul, zero_sub]
  rfl

theorem tame_conductor (hN : 0 < N) (hD : D a ≠ 0)
    (ho : (D a).order = -(N:ℤ)-1) :
    IsMultiplicativeConductor k⸨X⸩ χ (N+1) := by
  have hc := character_conductor a N hf hE hN hD ho
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro u hu
    exact (tame_eq a χ ht u (unitFiltration_antitone _ (by omega) hu)).trans (hc.trivial u hu)
  intro h
  exact hc.not_trivialOnPredecessor fun u hu =>
    (tame_eq a χ ht u (unitFiltration_antitone _ hN hu)).symm.trans (h u hu)

theorem tame_conductor_eq (hN : 0 < N) (hD : D a ≠ 0)
    (ho : (D a).order = -(N:ℤ)-1) :
    (canonicalLocalQuasiCharData k⸨X⸩ χ).conductor = N+1 :=
  (canonicalLocalQuasiCharData k⸨X⸩ χ).isConductor.unique
    (tame_conductor a N hf hE χ ht hN hD ho)

end GL3LLC.WittPolar
