import GL3LLC.FourierTameInduction
import GL3LLC.IwahoriDeterminantPhase

/-!
# A change of local coordinates as an extension of degree one

All operations on the Weil side will use ordinary restriction and
trace. The conductor, unit filtration and linearizer are preserved
exactly under the given order-preserving field identification.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

noncomputable section

variable {K F : Type} [Field K] [Field F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

structure LocalIdentification (K F : Type) [Field K] [Field F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] where
  e : K ≃+* F
  order : ∀ x, ord F (e x) = ord K x

namespace LocalIdentification

open ArtinTraceCharacter IwahoriDeterminantPhase

variable (a : LocalIdentification K F)

abbrev algebra : Algebra K F := a.e.toRingHom.toAlgebra

theorem extendsValuation :
    letI := a.algebra
    ValuativeExtension K F := by
  letI := a.algebra
  constructor
  intro x y
  rw [← ord_le_ord_iff,← ord_le_ord_iff]
  change (ord F (a.e _) ≤ ord F (a.e _)) ↔ _
  rw [a.order,a.order]

theorem continuous : Continuous a.e := by
  letI := a.algebra
  letI := a.extendsValuation
  exact LanglandsFirstMainLemma.continuous_algebraMap K F

def equiv :
    letI := a.algebra
    K ≃ₐ[K] F := by
  letI := a.algebra
  exact AlgEquiv.ofBijective (Algebra.ofId K F) a.e.bijective

theorem finite :
    letI := a.algebra
    Module.Finite K F := by
  letI := a.algebra
  exact Module.Finite.equiv a.equiv.toLinearEquiv

theorem degree :
    letI := a.algebra
    Module.finrank K F = 1 := by
  letI := a.algebra
  rw [← a.equiv.toLinearEquiv.finrank_eq,Module.finrank_self]

theorem separable :
    letI := a.algebra
    Algebra.IsSeparable K F := by
  letI := a.algebra
  constructor
  intro x
  obtain ⟨y,rfl⟩ := a.e.surjective x
  exact isSeparable_algebraMap (F := K) (K := F) y

theorem residue :
    letI := a.algebra
    letI := a.extendsValuation
    residueDegree K F = 1 := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  apply Nat.eq_one_of_dvd_one
  exact ⟨_, a.degree.symm.trans ((finrank_eq_ramificationIndex_mul_residueDegree K F).trans
    (Nat.mul_comm _ _))⟩

def units : Kˣ ≃* Fˣ := Units.mapEquiv a.e.toMulEquiv

@[simp] theorem units_coe (x : Kˣ) : (a.units x : F) = a.e x := rfl

theorem filtration (x : Kˣ) (n : ℕ) :
    a.units x ∈ unitFiltration F n ↔ x ∈ unitFiltration K n := by
  cases n with
  | zero => rw [mem_unitFiltration_zero,mem_unitFiltration_zero,units_coe,a.order]
  | succ n =>
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice,
      mem_unitFiltration_succ_iff_sub_mem_lattice,mem_lattice,mem_lattice,units_coe,
      ← map_one a.e,← map_sub,a.order]

def pull (χ : ContinuousQuasiChar F) : ContinuousQuasiChar K :=
  ⟨χ.toMonoidHom.comp a.units.toMonoidHom,
    χ.continuous.comp (Units.continuous_map a.continuous)⟩

@[simp] theorem pull_apply (χ : ContinuousQuasiChar F) (u : Kˣ) :
    a.pull χ u = χ (a.units u) := rfl

def pullData (ν : LocalQuasiCharData F) : LocalQuasiCharData K where
  character := a.pull ν.character
  conductor := ν.conductor
  isConductor := by
    refine ⟨fun u hu => ν.isConductor.trivial _ ((a.filtration u _).mpr hu),?_⟩
    intro r hr
    apply ν.isConductor.minimal r
    intro v hv
    obtain ⟨u,rfl⟩ := a.units.surjective v
    exact hr _ ((a.filtration u _).mp hv)

def psi (ψ : LocalAddCharData K) : LocalAddCharData F :=
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  traceAddCharData K F ψ

theorem psi_map (ψ : LocalAddCharData K) (x : K) :
    (a.psi ψ).character (a.e x) = ψ.character x := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  change (traceAddCharData K F ψ).character (algebraMap K F x) = _
  rw [traceAddCharData_apply,Algebra.trace_algebraMap,a.degree,one_smul]

theorem conductor (hc : residueCharacteristic K = 3)
    (ψ : LocalAddCharData K) (hψ : ψ.conductor = -1) : (a.psi ψ).conductor = -1 := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  exact Fourier.tame_trace_conductor K F (by rw [a.degree,hc]; decide) ψ hψ

theorem norm (x : Kˣ) :
    letI := a.algebra
    letI := a.finite
    normUnits K F (a.units x) = x := by
  letI := a.algebra
  letI := a.finite
  apply Units.ext
  rw [coe_normUnits,norm_apply]
  change Algebra.norm K (algebraMap K F (x : K)) = _
  rw [Algebra.norm_algebraMap,a.degree,pow_one]

theorem coefficient (ψ : LocalAddCharData K) (ν : LocalQuasiCharData F)
    (c : K) (hc : TwistCoefficient K ψ (a.pullData ν) c) :
    TwistCoefficient F (a.psi ψ) ν (a.e c) := by
  refine ⟨?_,?_⟩
  · rw [a.order,map_eq_zero_iff _ a.e.injective]
    exact hc.1
  intro v hv
  obtain ⟨u,rfl⟩ := a.units.surjective v
  rw [units_coe,← map_one a.e,← map_sub,← map_mul,psi_map]
  exact hc.2 u ((a.filtration u _).mp hv)

end LocalIdentification

end
end GL3LLC
