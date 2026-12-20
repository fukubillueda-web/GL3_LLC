import GL3LLC.CubicParameter
import GL3LLC.CubicTraceImage
import GL3LLC.StationaryQuadraticConductor

/-!
# Conductor bounds for adapted characters in the depressed cubic case

The field trace formula starts at the ceiling of half the level. Below
twice the wild different this entire layer is in the kernel. At equality
the exact trace conductor gives a nontrivial value on that layer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic ArtinTraceCharacter

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  [Algebra.IsSeparable F A.E]
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hm : 0 < m) (had : A.IsAdapted ψ)
  (w : ℕ) (hdiff : A.HasDifferent w)
  (ξ : ContinuousQuasiChar A.E)
  (ha : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ)

include hm had ha in
/-- The agreement with the simple character gives the linear trace phase
at the first layer specified by adaptedness, in either parity. -/
theorem adapted_linear (u : A.Eˣ) (hu : u ∈ unitFiltration A.E ((m+1)/2)) :
    ξ u = (traceAddCharData F A.E ψ).character (A.β * ((u : A.E) - 1)) := by
  rw [traceAddCharData_apply]
  rcases Nat.even_or_odd m with ⟨h, he⟩ | ⟨h, he⟩
  · exact agrees_even F A.E A.degree A.res A.pi A.uniformizer m ψ A.β A.θ had ξ ha
      h (by omega) (by omega) u (unitFiltration_antitone A.E (by omega) hu)
  · exact agrees_deep F A.E A.degree A.res A.pi A.uniformizer m ψ A.β A.θ had ξ ha u
      (unitFiltration_antitone A.E (by omega) hu)

include hψ hm had hdiff ha

/-- The conductor bound and the exact conductor at the even boundary. -/
theorem depressed_conductor :
    (m < 2*w → QuasiCharTrivialOnUnitFiltration A.E ξ ((m+1)/2)) ∧
    (m = 2*w → IsMultiplicativeConductor A.E ξ (w+1)) := by
  let ψE := traceAddCharData F A.E ψ
  have hc : ψE.conductor = (w : ℤ) - 1 := CubicTraceImage.traceAddCharData_conductor
    F A.E A.degree A.res w A.pi A.uniformizer hdiff ψ hψ
  have htriv (r : ℕ) (hr : (m+1)/2 ≤ r) (hrw : m+1 ≤ r+w) :
      QuasiCharTrivialOnUnitFiltration A.E ξ r := by
    intro u hu
    rw [A.adapted_linear ψ hm had ξ ha u (unitFiltration_antitone A.E hr hu)]
    have hx := StationaryQuadraticConductor.unit_displacement_mem A.E (by omega : 0 < r) hu
    have hb : A.β ∈ lattice A.E (-(m : ℤ)) := (mem_lattice A.E).mpr A.order.ge
    exact (ψE.trivialOnLattice_iff _).mpr (by omega) _ (mul_mem_lattice A.E hb hx)
  refine ⟨fun h => htriv _ le_rfl (by omega), ?_⟩
  intro he
  apply IsMultiplicativeConductor.of_succ_boundary (htriv _ (by omega) (by omega))
  intro hvan
  obtain ⟨y, hy, hy'⟩ := ψE.isConductor.exists_ne_one_of_lt (r := -(w : ℤ)) (by omega)
  have hx : y / A.β ∈ lattice A.E (w : ℤ) := by
    rw [div_mem_lattice_iff A.E _ _ (-(m : ℤ)) (w : ℤ) A.order,
      show -(m : ℤ) + w = -(w : ℤ) by omega]
    exact hy
  let u := positiveUnitOfLattice A.E (by omega : 0 < w) ⟨_, hx⟩
  have hβ : A.β ≠ 0 := (ord_ne_top_iff A.E).mp (by rw [A.order]; exact WithTop.coe_ne_top)
  have hv := hvan u.val u.property
  rw [A.adapted_linear ψ hm had ξ ha u.val (unitFiltration_antitone A.E (by omega) u.property),
    show (u.val : A.E) = 1 + y / A.β from coe_positiveUnitOfLattice A.E _ _,
    add_sub_cancel_left, mul_div_cancel₀ _ hβ] at hv
  exact hy' hv

/-- Numerical conductor and Swan statements for any conductor datum of
the given character. -/
theorem depressed_swan (ν : LocalQuasiCharData A.E) (hν : ν.character = ξ) :
    (m < 2*w → ν.conductor ≤ (m+1)/2 ∧ ν.conductor - 1 ≤ (m-1)/2) ∧
    (m = 2*w → ν.conductor = w+1 ∧ ν.conductor - 1 = w) := by
  obtain ⟨hlt, heq⟩ := A.depressed_conductor ψ hψ hm had w hdiff ξ ha
  constructor
  · intro h
    have hc : ν.conductor ≤ (m+1)/2 := by
      rw [← ν.trivialOnUnitFiltration_iff, hν]
      exact hlt h
    exact ⟨hc, by omega⟩
  · intro h
    have hc := ν.isConductor
    rw [hν] at hc
    have hcond := hc.unique (heq h)
    exact ⟨hcond, by omega⟩

end GL3LLC.CubicParameter
