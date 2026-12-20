import GL3LLC.LocalIdentification
import GL3LLC.FourierMatrixTransfer
import GL3LLC.CubicGaussianTransport

/-!
# Residual Gaussians under a local field identification

The induced square on residue fields commutes. The leading coefficient
at an even level is transported up to a square, since the two source
uniformizers differ after transport by a unit.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open CubicResidueData CubicTwistResidue CubicQuadraticGauss

noncomputable section

variable {K F D E : Type} [Field K] [Field F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace LocalIdentification

variable (a : LocalIdentification K F)

/-- The residue isomorphism induced by an order-preserving field identification. -/
def residueEquiv : ResidueField K ≃+* ResidueField F := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  have hfin : Module.finrank (ResidueField K) (ResidueField F) = 1 := by
    rw [← residueDegree_eq_finrank_residueField K F]
    exact a.residue
  letI : Module.Free (ResidueField K) (ResidueField F) :=
    Module.Free.of_divisionRing (ResidueField K) (ResidueField F)
  exact RingEquiv.ofBijective (extensionResidueMap K F)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfin)

/-- The same identification on integer representatives. -/
def integers (x : ringOfIntegers K) : ringOfIntegers F :=
  ⟨a.e x, (mem_lattice_zero_iff F).mp (by
    rw [mem_lattice, a.order, ← mem_lattice, mem_lattice_zero_iff]
    exact x.property)⟩

theorem residueEquiv_apply (x : ringOfIntegers K) :
    a.residueEquiv (residueMap K x) = residueMap F (a.integers x) := by
  letI := a.algebra
  letI := a.extendsValuation
  exact Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation K) (ValuativeRel.valuation F) x

theorem basePsi_equiv (ψ : LocalAddCharData K) (hψ : ψ.conductor = -1)
    (hψ' : (a.psi ψ).conductor = -1) (z : ResidueField K) :
    basePsi F (a.psi ψ) hψ' (a.residueEquiv z) = basePsi K ψ hψ z := by
  let t := teichmuller F (a.residueEquiv z)
  let x := a.integers (teichmuller K z)
  have hm : (x : F) - (t : F) ∈ lattice F 1 := by
    apply (residueMap_eq_residueMap_iff F x t).mp
    unfold x t
    rw [← residueEquiv_apply, residueMap_teichmuller, residueMap_teichmuller]
  have hu := ((a.psi ψ).trivialOnLattice_iff 1).mpr (by omega) _ hm
  have he := ContinuousAddChar.map_add_eq_mul (a.psi ψ).character
    ((x : F) - (t : F)) (t : F)
  rw [sub_add_cancel, hu, one_mul] at he
  change (a.psi ψ).character (a.e (teichmuller K z : K)) = _ at he
  rw [a.psi_map] at he
  rw [← basePsi_normalization, ← basePsi_normalization, he]

/-- Replacing the image of the uniformizer by any other uniformizer
changes the leading residue at even level by a nonzero square. -/
theorem leading_square
    (p : ringOfIntegers K) (hp : (ValuativeRel.valuation K).IsUniformizer (p : K))
    (p' : ringOfIntegers F) (hp' : (ValuativeRel.valuation F).IsUniformizer (p' : F))
    (m : ℕ) (hm : Even m) (β : K) (hβ : ord K β = ↑(-(m : ℤ))) :
    ∃ z : ResidueField F, z ≠ 0 ∧
      residueMap F (leadingUnit F p' hp' m (a.e β) ((a.order β).trans hβ)) =
        z ^ 2 * a.residueEquiv (residueMap K (leadingUnit K p hp m β hβ)) := by
  have ho : ord F ((p' : F) / a.e (p : K)) = 0 := by
    rw [ord_div, ord_uniformizer F hp', a.order, ord_uniformizer K hp]
    simp
  let u : ringOfIntegers F :=
    ⟨(p' : F) / a.e (p : K), (mem_lattice_zero_iff F).mp (by rw [mem_lattice, ho]; simp)⟩
  have hu : residueMap F u ≠ 0 := by
    intro hz
    have hu' : (p' : F) / a.e (p : K) ∈ lattice F 1 := (residueMap_eq_zero_iff F u).mp hz
    rw [mem_lattice, ho, ← WithTop.coe_zero, WithTop.coe_le_coe] at hu'
    omega
  have he : leadingUnit F p' hp' m (a.e β) ((a.order β).trans hβ) =
      a.integers (leadingUnit K p hp m β hβ) * u ^ m := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_pow]
    change a.e β * (p' : F)^m = a.e (β * (p : K)^m) * ((p' : F) / a.e (p : K))^m
    rw [map_mul, map_pow, div_pow, mul_assoc, mul_div_cancel₀ _
      (pow_ne_zero m ((map_ne_zero_iff _ a.e.injective).mpr hp.ne_zero))]
  obtain ⟨r, hr⟩ := hm
  refine ⟨residueMap F u ^ r, pow_ne_zero r hu, ?_⟩
  rw [residueEquiv_apply, he, map_mul, map_pow, ← pow_mul, mul_two, ← hr, mul_comm]

end LocalIdentification

namespace FieldSquare

variable [Field D] [Field E]
    [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K D] [ValuativeExtension K D] [Module.Finite K D]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (a : LocalIdentification K F) (b : LocalIdentification D E)
    (h : ∀ x, b.e (algebraMap K D x) = algebraMap F E (a.e x))
    (hdeg : Module.finrank K D = 3) (hres : residueDegree K D = 1)
    (hdeg' : Module.finrank F E = 3) (hres' : residueDegree F E = 1)

include h

/-- The commutative square descends to residue fields. -/
theorem commonResidue_map (x : ResidueField K) :
    b.residueEquiv (commonResidue K D hdeg hres x) =
      commonResidue F E hdeg' hres' (a.residueEquiv x) := by
  obtain ⟨u, rfl⟩ := (show ∃ u : ringOfIntegers K, residueMap K u = x from
    ⟨teichmuller K x, residueMap_teichmuller K x⟩)
  have h₁ : commonResidue K D hdeg hres (residueMap K u) =
      residueMap D (algebraMap (ringOfIntegers K) (ringOfIntegers D) u) :=
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation K) (ValuativeRel.valuation D) u
  have h₂ : commonResidue F E hdeg' hres' (residueMap F (a.integers u)) =
      residueMap E (algebraMap (ringOfIntegers F) (ringOfIntegers E) (a.integers u)) :=
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation E) _
  rw [h₁, b.residueEquiv_apply, a.residueEquiv_apply, h₂]
  exact congrArg (residueMap E) (Subtype.ext (h u))

/-- The normalized Gaussian in the even-level automorphic factor is
invariant under a local field square, for arbitrary source uniformizers. -/
theorem gaussian
    (p : ringOfIntegers D) (hp : (ValuativeRel.valuation D).IsUniformizer (p : D))
    (p' : ringOfIntegers E) (hp' : (ValuativeRel.valuation E).IsUniformizer (p' : E))
    (ψ : LocalAddCharData K) (hψ : ψ.conductor = -1) (hψ' : (a.psi ψ).conductor = -1)
    (m : ℕ) (hm : Even m) (β : D) (hβ : ord D β = ↑(-(m : ℤ))) :
    letI := residueFieldFintype K
    letI := residueFieldFintype F
    G (ResidueField K) (basePsi K ψ hψ)
        ((commonResidue K D hdeg hres).symm (residueMap D (leadingUnit D p hp m β hβ))) =
      G (ResidueField F) (basePsi F (a.psi ψ) hψ')
        ((commonResidue F E hdeg' hres').symm
          (residueMap E (leadingUnit E p' hp' m (b.e β) ((b.order β).trans hβ)))) := by
  letI := residueFieldFintype K
  letI := residueFieldFintype F
  let r := commonResidue K D hdeg hres
  let s := commonResidue F E hdeg' hres'
  have hs (x : ResidueField D) : s.symm (b.residueEquiv x) = a.residueEquiv (r.symm x) := by
    rw [RingEquiv.symm_apply_eq, ← commonResidue_map a b h hdeg hres hdeg' hres',
      RingEquiv.apply_symm_apply]
  obtain ⟨z, hz, he⟩ := b.leading_square p hp p' hp' m hm β hβ
  rw [he, map_mul, map_pow, Fourier.MatrixTransfer.G_square _ _ _
    ((map_ne_zero_iff _ s.symm.injective).mpr hz), hs]
  exact (CubicGaussianTransport.G_ringEquiv _ _ a.residueEquiv _ _
    (a.basePsi_equiv ψ hψ hψ') _).symm

end FieldSquare

end

end GL3LLC
