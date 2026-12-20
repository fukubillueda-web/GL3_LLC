import GL3LLC.BoundaryConceptualFactor
import GL3LLC.BoundaryModelScale
import GL3LLC.BoundaryLinear

/-!
# Scaling the additive character in the automorphic factor

Scaling the parameter and the linearizer by a unit scales the shifted
element by that same unit. The inverse change of additive character
cancels this change in the trace and in each residual Gaussian summand.
The two multiplicative characters supply the remaining scalar.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic CubicResidueData CubicTwistResidue
open CubicStationaryArithmetic CubicSourceGaussian

variable {F M : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup M] [Module ℂ M]
  {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hp : ¬ 3 ∣ m)
  (ρ : Representation ℂ (Group3 F) M) (ξ : ContinuousQuasiChar A.E)
  (hmodel : A.Model ψ ρ ξ) (u : Fˣ) (hu : ord F (u:F) = 0)
  (φ : LocalAddCharData F) (hφ : φ.conductor = -1)
  (hsc : ∀ t, φ.character t = ψ.character ((u:F)⁻¹*t))

/-- Reciprocal rescaling leaves the field, basis and simple character unchanged. -/
noncomputable abbrev rescaled : CubicParameter F m :=
  .mk A.E A.degree A.res A.pi A.uniformizer (algebraMap F A.E (u:F) * A.β)
    ((scaled_order F A.E A.β (u:F) hu).trans A.order) A.θ

include hsc

include hmodel in
theorem rescaled_model : (A.rescaled u hu).Model φ ρ ξ := by
  obtain ⟨ha,I,χ,ht,hi⟩ := hmodel
  exact ⟨ha,I,χ,rescale_adapted F A.E A.degree A.res A.pi A.uniformizer m ψ A.β ξ
    (u:F) hu φ hsc I χ ht,hi⟩

include hu in
theorem rescaled_linearizes (ν : LocalQuasiCharData F) (c : F)
    (hc : CubicWeil.Linearizes F ψ ν c) :
    CubicWeil.Linearizes F φ ν ((u:F)*c) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hc.1 with ⟨hd, rfl⟩ | ⟨hd, ho⟩
    · exact Or.inl ⟨hd, mul_zero _⟩
    · exact Or.inr ⟨hd, by rw [ord_mul, hu, zero_add, ho]⟩
  · intro v hv
    rw [hc.2.1 v hv, hsc, mul_assoc, inv_mul_cancel_left₀ u.ne_zero]
  · intro v hv
    rw [hc.2.2 v hv, hsc, mul_assoc, inv_mul_cancel_left₀ u.ne_zero]

include hψ hφ

private theorem rescaled_base (a : ringOfIntegers F) (ha : (a:F) = (u:F))
    (z : ResidueField F) :
    basePsi F φ hφ (residueMap F a * z) = basePsi F ψ hψ z := by
  let t := teichmuller F (residueMap F a * z)
  have hm : ((a * teichmuller F z : ringOfIntegers F) : F) - (t:F) ∈ lattice F 1 := by
    apply (residueMap_eq_residueMap_iff F _ _).mp
    rw [map_mul, residueMap_teichmuller, residueMap_teichmuller]
  have htriv := (φ.trivialOnLattice_iff 1).mpr (by omega) _ hm
  have he := ContinuousAddChar.map_add_eq_mul φ.character
    (((a * teichmuller F z : ringOfIntegers F) : F) - (t:F)) (t:F)
  rw [sub_add_cancel, htriv, one_mul, Subring.coe_mul, ha, hsc,
    inv_mul_cancel_left₀ u.ne_zero] at he
  rw [← basePsi_normalization, ← basePsi_normalization, he]

include hu in
theorem rescaled_factor (r : ℕ) (x : A.Eˣ)
    (hx : ord A.E (x:A.E) = ((-(r:ℤ)):WithTop ℤ))
    (hx' : ord A.E (↑(A.scalarUnits u * x) : A.E) = ((-(r:ℤ)):WithTop ℤ)) :
    factor F A.E A.degree A.res A.pi A.uniformizer φ hφ r (A.scalarUnits u * x) hx' =
      factor F A.E A.degree A.res A.pi A.uniformizer ψ hψ r x hx := by
  letI := residueFieldFintype F
  unfold factor
  split
  · let a : ringOfIntegers F :=
      ⟨(u:F), (mem_lattice_zero_iff F).mp (by rw [mem_lattice, hu]; simp)⟩
    let b := algebraMap (ringOfIntegers F) (ringOfIntegers A.E) a
    have hb : residueMap A.E b =
        commonResidue F A.E A.degree A.res (residueMap F a) :=
      (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
        (ValuativeRel.valuation F) (ValuativeRel.valuation A.E) a).symm
    have he : leadingUnit A.E A.pi A.uniformizer r (↑(A.scalarUnits u * x) : A.E) hx' =
        b * leadingUnit A.E A.pi A.uniformizer r (x:A.E) hx := by
      apply Subtype.ext
      exact mul_assoc _ _ _
    rw [he, map_mul, hb, map_mul, RingEquiv.symm_apply_apply]
    unfold CubicQuadraticGauss.G
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_assoc]
    exact rescaled_base ψ hψ u φ hφ hsc a rfl _
  · rfl

variable [CharZero F] [CharP (ResidueField F) 3]

include hp hmodel hu in
set_option maxHeartbeats 1100000 in
/-- A unit change of additive character multiplies the automorphic
epsilon factor by the inverse twisted central character at the unit. -/
theorem rescaled_epsilon (ν : ContinuousQuasiChar F) (s : ℂ) :
    epsilon F (twist F ρ ν) φ s =
      ((ξ (A.scalarUnits u) * ν (u^3) : ℂˣ) : ℂ)⁻¹ * epsilon F (twist F ρ ν) ψ s := by
  let μ := canonicalLocalQuasiCharData F ν
  let r := S m (μ.conductor-1)
  obtain ⟨c,x,hc,hx,ho⟩ := A.exists_linearized_shift ψ hψ hp μ
  have hc' := rescaled_linearizes ψ u hu φ hsc μ c hc
  have hx' : (↑(A.scalarUnits u * x) : A.E) = (A.rescaled u hu).β +
      algebraMap F A.E ((u:F)*c) := by
    change algebraMap F A.E (u:F) * (x:A.E) =
      algebraMap F A.E (u:F) * A.β + algebraMap F A.E ((u:F)*c)
    rw [hx, mul_add, map_mul]
  have ho' : ord A.E (↑(A.scalarUnits u * x) : A.E) = ((-(r:ℤ)):WithTop ℤ) :=
    (scaled_order F A.E (x:A.E) (u:F) hu).trans ho
  have hmodel' := A.rescaled_model ψ ρ ξ hmodel u hu φ hsc
  have hv := ((A.rescaled u hu).conceptual_factor_at φ hφ hp ρ ξ hmodel' μ
    ((u:F)*c) hc' (A.scalarUnits u * x) hx' ho').2 s
  have hnorm : normUnits F A.E (A.scalarUnits u) = u^3 := by
    apply Units.ext
    rw [coe_normUnits, norm_apply, Units.val_pow_eq_pow_val]
    change Algebra.norm F (algebraMap F A.E (u:F)) = _
    rw [Algebra.norm_algebraMap, A.degree]
  have htrace : φ.character (Algebra.trace F A.E (↑(A.scalarUnits u * x) : A.E)) =
      ψ.character (Algebra.trace F A.E (x:A.E)) := by
    change φ.character (Algebra.trace F A.E (algebraMap F A.E (u:F) * (x:A.E))) = _
    rw [hsc, ← Algebra.smul_def, map_smul, smul_eq_mul, inv_mul_cancel_left₀ u.ne_zero]
  change epsilon F (twist F ρ μ.character) φ s =
    ((ξ (A.scalarUnits u) * μ.character (u^3) : ℂˣ) : ℂ)⁻¹ *
      epsilon F (twist F ρ μ.character) ψ s
  rw [hv, (A.conceptual_factor_at ψ hψ hp ρ ξ hmodel μ c hc x hx ho).2 s]
  rw [A.rescaled_factor ψ hψ u hu φ hφ hsc r x ho ho', htrace,
    map_mul (normUnits F A.E), hnorm, map_mul, map_mul]
  simp only [Units.val_mul, mul_inv]
  ring

end GL3LLC.CubicParameter
