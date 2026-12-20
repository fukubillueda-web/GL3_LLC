import GL3LLC.TameHighNorm

/-!
# Tame transfer of the coefficient for a highly ramified twist

In degree prime to the residue characteristic the trace is onto on the
integer rings, by division by the degree. The trace of the maximal ideal
is in the maximal ideal by the linear coefficient estimate for the norm.
Together these give the additive conductor needed by the norm pullback.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.TameHighCoefficient

open ArtinTraceCharacter IwahoriDeterminantPhase

section Tower

variable (F T M : Type*) [Field F] [Field T] [Field M]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra F T] [Algebra F M] [Algebra T M] [IsScalarTower F T M]
  [ValuativeExtension F T] [ValuativeExtension F M] [ValuativeExtension T M]
  [Module.Finite F T] [Module.Finite T M] [Module.Finite F M]
  [Algebra.IsSeparable F T] [Algebra.IsSeparable T M] [Algebra.IsSeparable F M]

/-- Trace transitivity identifies the entire exact-conductor packages. -/
theorem trace_trans (ψ : LocalAddCharData F) :
    traceAddCharData T M (traceAddCharData F T ψ) = traceAddCharData F M ψ := by
  apply LocalAddCharData.eq_of_character_eq
  apply ContinuousAddChar.ext
  intro x
  rw [traceAddCharData_apply, traceAddCharData_apply, traceAddCharData_apply,
    Algebra.trace_trace]

end Tower

section NormTower

variable (F T M : Type*) [Field F] [Field T] [Field M]
  [TopologicalSpace F] [TopologicalSpace T] [TopologicalSpace M]
  [IsTopologicalRing F] [IsTopologicalRing T]
  [Algebra F T] [Algebra F M] [Algebra T M] [IsScalarTower F T M]
  [Module.Finite F T] [Module.Finite T M] [Module.Finite F M]
  [IsModuleTopology F T] [IsModuleTopology T M] [IsModuleTopology F M]

/-- The corresponding identity for the multiplicative character. -/
theorem compNorm_trans (χ : ContinuousQuasiChar F) :
    ((χ.compNorm : ContinuousQuasiChar T).compNorm : ContinuousQuasiChar M) =
      χ.compNorm := by
  apply ContinuousMonoidHom.ext
  intro x
  change χ (normUnits F T (normUnits T M x)) = χ (normUnits F M x)
  exact congrArg χ (Units.ext Algebra.norm_norm)

end NormTower

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [Algebra.IsSeparable F T]
  (hchar : residueCharacteristic F = 3) (hdeg : ¬ 3 ∣ Module.finrank F T)

include hchar in
private theorem ord_cast (n : ℕ) (hn : ¬ 3 ∣ n) : ord F (n : F) = 0 := by
  have hnn : 0 ≤ ord F (n : F) :=
    (ord_nonneg_iff_mem_integer F _).mpr (show (n : F) ∈ ringOfIntegers F by simp)
  have hnot : ¬ (n : F) ∈ lattice F 1 := by
    intro h
    have hr := (residueMap_eq_zero_iff F (n : ringOfIntegers F)).mpr h
    rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField F) (residueCharacteristic F),
      hchar] at hr
    exact hn hr
  rw [mem_lattice, not_le] at hnot
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hnot.trans_le le_top))
  rw [← ha] at hnn hnot ⊢
  norm_cast at hnn hnot ⊢
  omega

include hchar hdeg

/-- The degree is a unit, so the trace on integral elements is onto. -/
theorem trace_image_zero :
    Algebra.trace F T '' (lattice T 0 : Set T) = (lattice F 0 : Set F) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have ht := TameHighNorm.coefficient_bound F T _ rfl x 0 hx 1 Module.finrank_pos
    rw [elementarySymmetric_one, trace_apply] at ht
    exact lattice_antitone F (by positivity) ht
  · intro hy
    let n := Module.finrank F T
    have hn : ord F (n : F) = 0 := ord_cast F hchar n hdeg
    have hn0 : (n : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [hn])
    refine ⟨algebraMap F T (y / n), ?_, ?_⟩
    · have hmem : y / (n : F) ∈ lattice F 0 := by
        rw [div_mem_lattice_iff F _ _ 0 _ hn, add_zero]
        exact hy
      change algebraMap F T (y / (n : F)) ∈ lattice T 0
      rw [mem_lattice, ord_algebraMap]
      simpa using nsmul_le_nsmul_right ((mem_lattice F).mp hmem) (ramificationIndex F T)
    · rw [Algebra.trace_algebraMap, nsmul_eq_mul]
      exact mul_div_cancel₀ y hn0

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

include hψ

/-- A degree prime to three preserves additive conductor minus one. -/
theorem trace_conductor : (traceAddCharData F T ψ).conductor = -1 := by
  apply (traceAddCharData F T ψ).isConductor.unique
  apply IsAdditiveConductor.of_boundary
  · rw [neg_neg]
    intro x hx
    rw [traceAddCharData_apply]
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    simpa using (TameHighNorm.norm_bounds F T _ rfl 0 x (by simpa using hx)).1
  · rw [neg_neg, sub_self]
    intro hvan
    obtain ⟨y, hy, hne⟩ := ψ.isConductor.exists_ne_one_of_lt (r := 0) (by omega)
    have hmem : y ∈ Algebra.trace F T '' (lattice T 0 : Set T) := by
      rw [trace_image_zero F T hchar hdeg]
      exact hy
    obtain ⟨x, hx, rfl⟩ := hmem
    exact hne (hvan x hx)

variable [IsTopologicalRing F] [IsModuleTopology F T]

/-- Transfer a highly ramified twist together with its ordinary linearizer. -/
theorem exists_pullback (e : ℕ) (he : ramificationIndex F T = e)
    (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hdpos : 0 < d)
    (t : Fˣ) (hlin : TwistCoefficient F ψ ν (t : F)) :
    ∃ νT : LocalQuasiCharData T, νT.character = ν.character.compNorm ∧
      νT.conductor = e*d+1 ∧
      TwistCoefficient T (traceAddCharData F T ψ) νT (algebraMap F T (t : F)) := by
  have hc := trace_conductor F T hchar hdeg ψ hψ
  obtain ⟨hcond, hcoeff⟩ := TameHighNorm.high_norm F T e he ψ hc ν d hd hdpos t hlin
  exact ⟨⟨_, _, hcond⟩, rfl, rfl, hcoeff _ rfl⟩

end GL3LLC.TameHighCoefficient
