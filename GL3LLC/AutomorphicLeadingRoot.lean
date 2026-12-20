import GL3LLC.BoundaryArtinSchreier
import GL3LLC.CubicTwistResidue

/-!
# Leading coefficients of automorphic self-twists

The character identity on the depth-`3*b` test elements descends to
the residue field. Frobenius invariance of the absolute trace turns
the linear and cubic terms into a single pairing against a cube.
Nondegeneracy gives the additive equation for the leading coefficient.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicLeadingRoot

open CubicTwistResidue CubicResidueData ResidualCharThree

section FiniteField

variable (k : Type*) [Field k] [Fintype k] [CharP k 3]

local instance : Algebra (ZMod 3) k := ZMod.algebra k 3

/-- The annihilator condition for one linear and one cubic term. -/
theorem frobenius_duality (a b : k) :
    (∀ z : k, absoluteTraceAddCharThreeUnits k standardPsi0 (a * z + b * z ^ 3) = 1) ↔
      a ^ 3 + b = 0 := by
  have he (z : k) :
      absoluteTraceThree k (a * z + b * z ^ 3) =
        absoluteTraceThree k ((a ^ 3 + b) * z ^ 3) := by
    rw [add_mul, ← mul_pow, map_add, map_add, absoluteTraceThree_cube]
  simp_rw [BoundaryArtinSchreier.standard_phase_iff_trace, he]
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 3) k 1
    obtain ⟨z, hz⟩ := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) k).surjective
      (x / (a ^ 3 + b))
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at hz
    change z ^ 3 = _ at hz
    have hv := h z
    rw [hz, mul_div_cancel₀ _ hn] at hv
    exact one_ne_zero (hx.symm.trans hv)
  · intro h z
    rw [h, zero_mul, map_zero]

/-- The sign of the base residue character disappears because its cube
equals itself. -/
theorem residue_root (ε S A γ : k) (hε : ε ^ 2 = 1)
    (hphase : ∀ z : k,
      absoluteTraceAddCharThreeUnits k standardPsi0 (ε * (γ * (-2 * S * z + A ^ 2 * z ^ 3))) =
      absoluteTraceAddCharThreeUnits k standardPsi0 (ε * (2 * z * γ ^ 3))) :
    γ ^ 9 + S ^ 3 * γ ^ 3 + A ^ 2 * γ = 0 := by
  have h₂ : (2 : k) = -1 := by
    have h₃ : (3 : k) = 0 := CharP.cast_eq_zero k 3
    linear_combination h₃
  have hf : (ε * (S * γ + γ ^ 3)) ^ 3 + ε * (A ^ 2 * γ) = 0 := by
    apply (frobenius_duality k _ _).mp
    intro z
    have he : ε * (S * γ + γ ^ 3) * z + ε * (A ^ 2 * γ) * z ^ 3 =
        ε * (γ * (-2 * S * z + A ^ 2 * z ^ 3)) - ε * (2 * z * γ ^ 3) := by
      rw [h₂]
      ring
    rw [he, AddChar.map_sub_eq_div, hphase, div_eq_one]
  have hε₃ : ε ^ 3 = ε := by rw [pow_succ, hε, one_mul]
  have hε₀ : ε ≠ 0 := by intro he; simp [he] at hε
  rw [mul_pow, hε₃, add_pow_char] at hf
  apply mul_left_cancel₀ hε₀
  linear_combination hf

end FiniteField

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (b : ℕ)
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))

/-- The scaled second coefficient can have zero reduction. -/
def scaledSecond (s : F) (hs : s ∈ lattice F (-((2*b : ℕ) : ℤ))) :
    ringOfIntegers F :=
  ⟨s * (ϖ : F) ^ (2*b), (mem_lattice_zero_iff F).mp (by
    have hp : (ϖ : F) ^ (2*b) ∈ lattice F ((2*b : ℕ) : ℤ) := by
      rw [mem_lattice, ord_pow, ord_uniformizer F hϖ]
      norm_cast
      simp
    simpa only [neg_add_cancel] using mul_mem_lattice F hs hp)⟩

variable [CharP (ResidueField F) 3]

/-- The residue identity of `prop:source-self-twist-bound` follows
from the actual local character identity on the test layer. -/
theorem leading_root (ψ : LocalAddCharData F) (ε : ResidueField F) (hε : ε ^ 2 = 1)
    (hred : ∀ x : ringOfIntegers F, ψ.character (x : F) =
      absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (ε * residueMap F x))
    (s : F) (hs : s ∈ lattice F (-((2*b : ℕ) : ℤ)))
    (A : F) (hA : ord F A = ((-((4*b : ℕ) : ℤ)) : WithTop ℤ))
    (c : F) (hc : ord F c = ((-(b : ℤ)) : WithTop ℤ))
    (hphase : ∀ z : F, z ∈ lattice F ((3*b : ℕ) : ℤ) →
      ψ.character (c * (-2 * s * z + A ^ 2 * z ^ 3)) = ψ.character (2 * z * c ^ 3)) :
    let γ := residueMap F (leadingUnit F ϖ hϖ b c hc)
    let S := residueMap F (scaledSecond F b ϖ hϖ s hs)
    let A₀ := residueMap F (leadingUnit F ϖ hϖ (4*b) A hA)
    γ ^ 9 + S ^ 3 * γ ^ 3 + A₀ ^ 2 * γ = 0 := by
  letI := residueFieldFintype F
  let c₀ := leadingUnit F ϖ hϖ b c hc
  let s₀ := scaledSecond F b ϖ hϖ s hs
  let a₀ := leadingUnit F ϖ hϖ (4*b) A hA
  apply residue_root (ResidueField F) ε _ _ _ hε
  intro w
  let u := teichmuller F w
  let z : F := (u : F) * (ϖ : F) ^ (3*b)
  have hz : z ∈ lattice F ((3*b : ℕ) : ℤ) := by
    have hu := (mem_lattice_zero_iff F).mpr u.property
    have hp : (ϖ : F) ^ (3*b) ∈ lattice F ((3*b : ℕ) : ℤ) := by
      rw [mem_lattice, ord_pow, ord_uniformizer F hϖ]
      norm_cast
      simp
    simpa only [zero_add] using mul_mem_lattice F hu hp
  let L := c₀ * (-2 * s₀ * u + a₀ ^ 2 * u ^ 3)
  let R := 2 * u * c₀ ^ 3
  have hl : (L : F) = c * (-2 * s * z + A ^ 2 * z ^ 3) := by
    dsimp only [L, c₀, s₀, a₀, leadingUnit, scaledSecond, z]
    push_cast
    rw [show ((2 : ringOfIntegers F) : F) = 2 by norm_cast]
    ring
  have hr : (R : F) = 2 * z * c ^ 3 := by
    dsimp only [R, c₀, leadingUnit, z]
    push_cast
    rw [show ((2 : ringOfIntegers F) : F) = 2 by norm_cast]
    ring
  have hv := hphase z hz
  rw [← hl, ← hr, hred, hred] at hv
  simpa only [L, R, u, map_mul, map_add, map_neg, map_ofNat, map_pow, residueMap_teichmuller]
    using hv

end GL3LLC.AutomorphicLeadingRoot
