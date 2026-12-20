import GL3LLC.CyclicCubicDerivative
import GL3LLC.CyclicCubicVariation
import GL3LLC.BoundaryNormalizedCharacter

/-!
# The leading derivative of a cyclic cubic and the last character layer

In equal residue fields, the two conjugate differences divided by
π^(b+1) have leading terms −a_g and −2a_g. This determines D₀ using
the same compatible uniformizer as the normalized inducing character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData StationaryLeadingTrace ResidualCharThree

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {m : ℕ} (A : CubicParameter F m)

local notation "ι" => algebraMap F A.E
local notation "ι₀" => algebraMap (ringOfIntegers F) (ringOfIntegers A.E)
local notation "π" => (A.pi : A.E)

omit [CharP (ResidueField F) 3] in
private theorem residue_lift_digit (v : ringOfIntegers F) :
    residueMap A.E (ι₀ v) = A.resEquiv (residueMap F v) :=
  (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation F) (ValuativeRel.valuation A.E) v).symm

omit [CharP (ResidueField F) 3] in
private theorem factor_digit (b : ℕ) (x : A.E) (z : ResidueField F)
    (hx : x - 1 - ι (teichmuller F z : F) * π^b ∈ lattice A.E ((b+1:ℕ):ℤ)) :
    ∃ v : ringOfIntegers A.E, x = 1 + (v:A.E) * π^b ∧
      residueMap A.E v = A.resEquiv z := by
  have hpow : ord A.E (π^b) = ((b:ℤ):WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer A.E A.uniformizer]
    simp
  let t := ι₀ (teichmuller F z)
  have hsub : (x-1) / π^b - (t:A.E) ∈ lattice A.E 1 := by
    rw [div_sub' (pow_ne_zero b A.uniformizer.ne_zero), mul_comm (π^b),
      div_mem_lattice_iff A.E _ _ _ _ hpow]
    rw [Nat.cast_add, Nat.cast_one] at hx
    exact hx
  have hint := add_mem_lattice A.E (lattice_antitone A.E (by decide : (0:ℤ) ≤ 1) hsub)
    ((mem_lattice_zero_iff A.E).mpr t.property)
  rw [sub_add_cancel] at hint
  let v : ringOfIntegers A.E := ⟨_,(mem_lattice_zero_iff A.E).mp hint⟩
  refine ⟨v, ?_, ?_⟩
  · change x = 1 + (x-1)/π^b * π^b
    rw [div_mul_cancel₀ _ (pow_ne_zero b A.uniformizer.ne_zero)]
    ring
  · rw [(residueMap_eq_residueMap_iff A.E v t).mpr hsub,
      A.residue_lift_digit, residueMap_teichmuller]

private theorem derivative_product {K : Type} [Field K] (p q r u v : K) (b : ℕ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : q / p = 1 + u * p^b)
    (hv : r / q = 1 + v * p^b) :
    (p-q)*(p-r) / p^(2*b+2) = u * (u+v+u*v*p^b) := by
  rw [div_eq_iff hp] at hu
  rw [div_eq_iff hq] at hv
  rw [hv, hu, pow_add, mul_comm 2 b, pow_mul, div_eq_iff (mul_ne_zero
    (pow_ne_zero _ (pow_ne_zero b hp)) (pow_ne_zero _ hp))]
  ring

section Cyclic

variable [IsGalois F A.E] (g : A.E ≃ₐ[F] A.E) (hg : g ≠ 1)
  (h : ℕ) (hd : A.HasDifferent h) (b : ℕ) (hh : h = 2*b) (hb : 0 < b)
  (hbreak : ord A.E (g (A.pi:A.E) / (A.pi:A.E) - 1) = ((b:ℤ):WithTop ℤ))
  (z : ResidueField F)
  (hz : g (A.pi:A.E) / (A.pi:A.E) - 1 - algebraMap F A.E (teichmuller F z : F) * (A.pi:A.E)^b ∈ lattice A.E ((b+1:ℕ):ℤ))

include hg hh hb hbreak hz in
theorem cyclic_derivative_digit : A.derivativeDigit h hd = -(z^2) := by
  have hU := factor_digit A b (g π / π) z hz
  rcases hU with ⟨u,hu,hu₀⟩
  have hv := CyclicCubicVariation.conjugate_digit F A.E A.degree A.res A.pi
    A.uniformizer g b hb hbreak z hz
  rw [map_div₀] at hv
  obtain ⟨v,hv,hv₀⟩ := factor_digit A b (g (g π) / g π) z hv
  have he : normalizedDerivativeIntegral F A.E h A.pi A.uniformizer hd =
      u * (u + v + u*v*A.pi^b) := by
    apply Subtype.ext
    change Polynomial.aeval π (Polynomial.derivative (minpoly F π)) / π^(h+2) = _
    rw [CyclicCubicDerivative.derivative F A.E A.degree A.res A.pi A.uniformizer g hg, hh]
    exact derivative_product π (g π) (g (g π)) (u:A.E) (v:A.E) b
      A.uniformizer.ne_zero ((map_ne_zero_iff g g.injective).mpr A.uniformizer.ne_zero) hu hv
  have hπ : residueMap A.E A.pi = 0 := by
    rw [residueMap_eq_zero_iff, mem_lattice, ord_uniformizer A.E A.uniformizer]
    simp
  have hthree : (3:ResidueField F) = 0 := CharP.cast_eq_zero _ 3
  rw [derivativeDigit, leadingDerivativeResidue, he, map_mul (residueMap A.E), map_add, map_add, map_mul (residueMap A.E),
    map_pow (residueMap A.E), hπ, zero_pow hb.ne', mul_zero, add_zero, hu₀, hv₀, ← map_add A.resEquiv, ← map_mul A.resEquiv,
    RingEquiv.symm_apply_apply]
  linear_combination z^2 * hthree

end Cyclic

variable [CharZero F] (ψ : LocalAddCharData F) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hh : 0 < h) (hm : m = 2*h) (hd : A.HasDifferent h)
  (a : ResidueField F) (hn : A.Normalized a)
  (χ : ContinuousQuasiChar A.E)
  (hl : ∀ u : A.Eˣ, u ∈ unitFiltration A.E h →
    χ u = ψ.character (Algebra.trace F A.E (A.β * ((u:A.E)-1))))

local notation "Ψ" => absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0

include hψ₀ hh hm hn hl in
/-- The top character value for the actual parameter and inducing
character, with the compatible uniformizer used to compute D₀. -/
theorem boundary_inducing_digit (z : ResidueField F) :
    ∃ x : A.Eˣ, (x:A.E)-1 = ι (teichmuller F z : F) * π^h ∧
      χ x = Ψ (a * A.derivativeDigit h hd * z) := by
  let t := teichmuller F z
  let v := ι₀ (teichmuller F a * t)
  have hp : ord A.E (π^h) = ((h:ℤ):WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer A.E A.uniformizer]
    simp
  have hy : ι (t:F) * π^h ∈ lattice A.E (h:ℤ) := by
    have ht : ι (t:F) ∈ lattice A.E 0 := (mem_lattice_zero_iff A.E).mpr (ι₀ t).property
    simpa only [zero_add] using mul_mem_lattice A.E ht ((mem_lattice A.E).mpr hp.ge)
  let x := positiveUnitOfLattice A.E hh ⟨_,hy⟩
  have hx : (x.val:A.E)-1 = ι (t:F) * π^h := by
    rw [show (x.val:A.E) = 1 + ι (t:F)*π^h from coe_positiveUnitOfLattice A.E _ _,
      add_sub_cancel_left]
  have he : A.β * ((x.val:A.E)-1) = (v:A.E) / π^h := by
    rw [hx, eq_div_iff (pow_ne_zero h A.uniformizer.ne_zero)]
    change _ = ι ((teichmuller F a:F)*(t:F))
    rw [map_mul, ← show A.β * π^m = ι (teichmuller F a:F) from hn,
      show π^m = π^h * π^h by rw [← pow_add, ← two_mul, ← hm]]
    ring
  have ht : Algebra.trace F A.E ((v:A.E) / π^h) ∈ lattice F 0 := by
    have hv : (v:A.E)/π^h ∈ lattice A.E (-(h:ℤ)) := by
      rw [div_mem_lattice_iff A.E _ _ _ _ hp, add_neg_cancel]
      exact (mem_lattice_zero_iff A.E).mpr v.property
    have hi : Algebra.trace F A.E ((v:A.E) / π^h) ∈
        (lattice F ((-(h:ℤ) + ((h:ℤ)+2))/3) : Set F) := by
      rw [← CubicTraceImage.trace_lattice_eq F A.E A.degree A.res A.pi
        A.uniformizer ((h:ℤ)+2) hd (-(h:ℤ))]
      exact ⟨_,hv,rfl⟩
    exact lattice_antitone F (by omega) hi
  let u : ringOfIntegers F := ⟨_,(mem_lattice_zero_iff F).mp ht⟩
  have hu : residueMap F u = a * A.derivativeDigit h hd * z := by
    apply A.resEquiv.injective
    rw [← A.leading_trace_residue h hd v u rfl, map_mul A.resEquiv,
      map_mul A.resEquiv, derivativeDigit, RingEquiv.apply_symm_apply,
      A.residue_lift_digit, map_mul (residueMap F), residueMap_teichmuller,
      residueMap_teichmuller, map_mul A.resEquiv]
    ring
  refine ⟨x.val,hx,?_⟩
  rw [hl _ x.property, he, ← hu]
  exact Units.ext (hψ₀ u)

end GL3LLC.CubicParameter
