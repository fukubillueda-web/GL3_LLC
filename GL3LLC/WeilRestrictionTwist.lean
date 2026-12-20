import GL3LLC.LocalWeilSmooth

/-!
# Restriction of Weil representations and their twists

Restriction transports a twist by the field norm. Its determinant on a
base scalar is the original determinant raised to the extension degree.
Both identities allow a chosen isomorphic model over the upper field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory FiniteGaloisRepresentations CubicInductionConstant MonomialInduction

noncomputable section

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [Algebra.IsSeparable F T]
  (V : FDRep ℂ (W F))

/-- Restriction along the inclusion associated to the chosen algebraic closures. -/
def restrict : FDRep ℂ (W T) := resRep (inclusion F T) V

@[simp] theorem restrict_apply (g : W T) (v : V) :
    (restrict F T V).ρ g v = V.ρ (inclusion F T g) v := rfl

@[simp] theorem finrank_restrict :
    Module.finrank ℂ (restrict F T V) = Module.finrank ℂ V := rfl

/-- Pull a basic open subgroup back using the identification of the closures. -/
theorem small_inclusion (S : Finset (AlgebraicClosure F)) (g : W T)
    (hg : small T (S.map (closureEquiv F T).symm.toEquiv.toEmbedding) g) :
    small F S (inclusion F T g) := by
  let σ := closureEquiv F T
  have hfix (z : AlgebraicClosure F) (hz : g.val (σ.symm z) = σ.symm z) :
      (inclusion F T g).val z = z := by
    have h := inclusion_apply F T g (σ.symm z)
    change (inclusion F T g).val (σ (σ.symm z)) = σ (g.val (σ.symm z)) at h
    rwa [hz, σ.apply_symm_apply] at h
  constructor
  · rintro z ⟨n, hn, hz⟩
    apply hfix
    apply hg.1
    have hchar : residueCharacteristic F = residueCharacteristic T := by
      letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
      exact Algebra.ringChar_eq _ _
    exact ⟨n, hchar ▸ hn, by rw [← map_pow, hz, map_one]⟩
  · intro z hz
    exact hfix z (hg.2 _ (Finset.mem_map.mpr ⟨z, hz, rfl⟩))

theorem smooth_restrict (hV : smooth F V) : smooth T (restrict F T V) := by
  obtain ⟨S, hS⟩ := hV
  exact ⟨S.map (closureEquiv F T).symm.toEquiv.toEmbedding,
    fun g hg => hS _ (small_inclusion F T S g hg)⟩

@[simp] theorem determinant_restrict (g : W T) :
    determinantCharacter (restrict F T V) g = determinantCharacter V (inclusion F T g) :=
  Units.ext rfl

variable (V' : FDRep ℂ (W T)) (i : restrict F T V ≅ V')

include i in
theorem finrank_restrict_iso : Module.finrank ℂ V' = Module.finrank ℂ V :=
  (FDRep.isoToLinearEquiv i).finrank_eq.symm

include i in
theorem smooth_restrict_iso (hV : smooth F V) : smooth T V' := by
  obtain ⟨S, hS⟩ := smooth_restrict F T V hV
  refine ⟨S, fun g hg => ?_⟩
  rw [FDRep.Iso.conj_ρ i, hS g hg]
  ext v
  exact (FDRep.isoToLinearEquiv i).apply_symm_apply v

include i in
theorem determinant_restrict_iso (g : W T) :
    determinantCharacter V' g = determinantCharacter V (inclusion F T g) := by
  apply Units.ext
  change LinearMap.det (V'.ρ g) = LinearMap.det ((restrict F T V).ρ g)
  rw [FDRep.Iso.conj_ρ i]
  exact LinearMap.det_conj _ (FDRep.isoToLinearEquiv i)

variable (ω : ContinuousQuasiChar F) (χ : ContinuousQuasiChar T)
  (hω : determinantCharacter V = lift F ω) (hχ : determinantCharacter V' = lift T χ)

include i hω hχ in
theorem determinant_restrict_norm (u : Tˣ) :
    χ u = ω (normUnits F T u) := by
  obtain ⟨g, rfl⟩ := (reciprocity T).1 u
  have h := determinant_restrict_iso F T V V' i g
  rwa [hω, hχ, lift_apply, lift_apply, recMap_inclusion] at h

include i hω hχ in
theorem determinant_restrict_base (c : Fˣ) :
    χ (Units.map (algebraMap F T).toMonoidHom c) = ω c ^ Module.finrank F T := by
  rw [determinant_restrict_norm F T V V' i ω χ hω hχ, ← map_pow]
  apply congrArg ω
  apply Units.ext
  change Algebra.norm F (algebraMap F T (c : F)) = (↑(c ^ Module.finrank F T) : F)
  rw [Algebra.norm_algebraMap, Units.val_pow_eq_pow_val]

/-- Transport the chosen model by an arbitrary character of the upper Weil group. -/
def twistRestrictIso (μ : W T →* ℂˣ) :
    twist (restrict F T V) μ ≅ twist V' μ := by
  let L := FDRep.isoToLinearEquiv i
  refine Action.mkIso L.toFGModuleCatIso (fun g => ?_)
  ext : 1
  change L.toLinearMap.comp ((μ g : ℂ) • (restrict F T V).ρ g) =
    ((μ g : ℂ) • V'.ρ g).comp L.toLinearMap
  ext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, FDRep.Iso.conj_ρ i,
    LinearEquiv.conj_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, L]

variable [IsTopologicalRing F] [IsModuleTopology F T]

theorem restrict_twist (ν : ContinuousQuasiChar F) :
    restrict F T (twist V (lift F ν)) = twist (restrict F T V) (lift T ν.compNorm) := by
  rw [lift_compNorm]
  rfl

include i in
theorem restrict_twist_iso (ν : ContinuousQuasiChar F) :
    Nonempty (restrict F T (twist V (lift F ν)) ≅ twist V' (lift T ν.compNorm)) := by
  rw [restrict_twist]
  exact ⟨twistRestrictIso F T V V' i _⟩

include i in
theorem determinant_restrict_twist_iso (ν : ContinuousQuasiChar F) (g : W T) :
    determinantCharacter (twist V' (lift T ν.compNorm)) g =
      determinantCharacter (twist V (lift F ν)) (inclusion F T g) := by
  obtain ⟨j⟩ := restrict_twist_iso F T V V' i ν
  exact determinant_restrict_iso F T _ _ j g

end

end GL3LLC.LocalWeil
