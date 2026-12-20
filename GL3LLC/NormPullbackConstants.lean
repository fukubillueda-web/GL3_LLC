import GL3LLC.BoundaryCompositumNorm
import GL3LLC.ClassicalGodementJacquet
import GL3LLC.ArtinTraceCharacter

/-!
# Norm pullback of local constants

For `lem:norm-pullback-local-constants`, scalar extension identifies the
relative norm and trace, even for an inseparable extension. The formula
at the central point also follows directly from transitivity of the two
absolute norms and traces.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.NormPullbackConstants

open BoundaryCompositum GodementJacquet ArtinTraceCharacter
open scoped TensorProduct

variable (F E T K : Type) [Field F] [Field E] [Field T] [Field K]
  [Algebra F E] [Algebra F T] [Algebra F K] [Algebra E K] [Algebra T K]
  [IsScalarTower F E K] [IsScalarTower F T K]
  [Module.Finite F E] [Module.Finite F T] [Module.Finite T K]
  (hK : Module.finrank E K = Module.finrank F T)

local notation "n" => Module.finrank F T
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap E K))

section BaseChange

variable (hgen : Algebra.adjoin E (Set.range (algebraMap T K)) = ⊤)

include hK hgen in
private theorem scalar_extension (x : E) :
    ∃ e : (T ⊗[F] E) ≃ₗ[T] K, Algebra.lmul T K (algebraMap E K x) =
      e.conj ((Algebra.lmul F E x).baseChange T) := by
  let f : (T ⊗[F] E) →ₐ[T] K := Algebra.TensorProduct.lift (Algebra.ofId T K)
    (IsScalarTower.toAlgHom F E K) (fun _ _ => mul_comm _ _)
  have hf (t : T) (y : E) :
      f (t ⊗ₜ[F] y) = algebraMap T K t * algebraMap E K y :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ Algebra.adjoin E (Set.range (algebraMap T K)) := hgen.symm ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨t, rfl⟩ := hz
      exact ⟨t ⊗ₜ[F] 1, by rw [hf, map_one, mul_one]⟩
    | algebraMap x => exact ⟨1 ⊗ₜ[F] x, by rw [hf, map_one, one_mul]⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨v, rfl⟩ := hv
      exact ⟨u+v, map_add f _ _⟩
    | mul _ _ _ _ hu hv =>
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨v, rfl⟩ := hv
      exact ⟨u*v, map_mul f _ _⟩
  have hdim : Module.finrank T (T ⊗[F] E) = Module.finrank T K := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, swapped_degree F E T K hK]
  let e := AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.toLinearMap)).mpr hsurj, hsurj⟩
  refine ⟨e.toLinearEquiv, ?_⟩
  rw [Algebra.baseChange_lmul]
  ext y
  change algebraMap E K x * y = e ((1 ⊗ₜ[F] x) * e.symm y)
  have he : e (1 ⊗ₜ[F] x) = algebraMap E K x :=
    (hf 1 x).trans (by rw [map_one, one_mul])
  rw [map_mul, he, e.apply_symm_apply]

include hK hgen in
/-- The relative norm and trace of the embedded unit after scalar extension.
There is no separability condition on the lower field extension. -/
theorem norm_trace_baseChange (X : Eˣ) :
    normUnits T K (ι X) = Units.map (algebraMap F T).toMonoidHom (normUnits F E X) ∧
      Algebra.trace T K (ι X : K) = algebraMap F T (Algebra.trace F E (X:E)) := by
  obtain ⟨e, he⟩ := scalar_extension F E T K hK hgen (X:E)
  constructor
  · apply Units.ext
    change Algebra.norm T (algebraMap E K (X:E)) = algebraMap F T (Algebra.norm F (X:E))
    rw [Algebra.norm_apply, Algebra.norm_apply, he, LinearEquiv.conj_apply,
      LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_baseChange]
  · change Algebra.trace T K (algebraMap E K (X:E)) = _
    rw [Algebra.trace_apply, Algebra.trace_apply, he, LinearMap.trace_conj', LinearMap.trace_baseChange]

include hK in
/-- Coprime degrees imply the two scalar extension identities on any
full-degree compositum. -/
theorem norm_trace_coprime (hcop : (Module.finrank F E).Coprime (Module.finrank F T)) (X : Eˣ) :
    normUnits T K (ι X) = Units.map (algebraMap F T).toMonoidHom (normUnits F E X) ∧
      Algebra.trace T K (ι X : K) = algebraMap F T (Algebra.trace F E (X:E)) := by
  have hd := swapped_degree F E T K hK
  exact ⟨Units.ext (norm_baseChange F T E K hcop.symm hd (X:E)),
    trace_baseChange F T E K hcop.symm hd (X:E)⟩

end BaseChange

variable [Module.Finite E K]

include hK in
/-- The three arguments seen by the original characters after pulling back.
Only the degree condition is needed for these absolute identities. -/
theorem norm_trace_power (X : Eˣ) :
    normUnits E K (ι X) = X ^ n ∧
      normUnits F T (normUnits T K (ι X)) = normUnits F E X ^ n ∧
      Algebra.trace F T (Algebra.trace T K (ι X : K)) = n • Algebra.trace F E (X:E) := by
  have h₁ : normUnits E K (ι X) = X ^ n := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change Algebra.norm E (algebraMap E K (X:E)) = _
    rw [Algebra.norm_algebraMap, hK]
  refine ⟨h₁, ?_, ?_⟩
  · rw [← map_pow, ← h₁]
    exact Units.ext (norm_commute F E T K (ι X : K)).symm
  · rw [← trace_commute F E T K]
    change Algebra.trace F E (Algebra.trace E K (algebraMap E K (X:E))) = _
    rw [Algebra.trace_algebraMap, hK, map_nsmul]

section Characters

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F T] [Algebra.IsSeparable F T]
  [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace K] [IsModuleTopology E K]
  [IsTopologicalRing F] [IsModuleTopology F T]
  (ξ : ContinuousQuasiChar E) (ν : ContinuousQuasiChar F) (ψ : LocalAddCharData F)
  (X : Eˣ)

local notation "ψT" => traceAddCharData F T ψ
local notation "ξT" => ContinuousQuasiChar.compNorm (S := K) ξ
local notation "νT" => ContinuousQuasiChar.compNorm (S := T) ν

include hK in
theorem character_power :
    ξT (ι X) = ξ X ^ n ∧
      νT (normUnits T K (ι X)) = ν (normUnits F E X) ^ n ∧
      (ψT).character (Algebra.trace T K (ι X : K)) =
        ψ.character (Algebra.trace F E (X:E)) ^ n := by
  obtain ⟨h₁, h₂, h₃⟩ := norm_trace_power F E T K hK X
  refine ⟨?_, ?_, ?_⟩
  · change ξ (normUnits E K (ι X)) = _
    rw [h₁, map_pow]
  · change ν (normUnits F T (normUnits T K (ι X))) = _
    rw [h₂, map_pow]
  · rw [traceAddCharData_apply, h₃]
    exact AddChar.map_nsmul_eq_pow ψ.character.toAddChar _ _

include hK in
/-- The central-value calculation works for any pair of constants with
the two displayed factorizations in `eq:conceptual-matrix-factor`. -/
theorem conceptual (ΔF ΔT gF gT : ℂ) (hgF : gF ≠ 0)
    (hF : ΔF = (ξ X : ℂ)⁻¹ * (ν (normUnits F E X) : ℂ)⁻¹ *
      (ψ.character (Algebra.trace F E (X:E)) : ℂ) * gF)
    (hT : ΔT = (ξT (ι X) : ℂ)⁻¹ * (νT (normUnits T K (ι X)) : ℂ)⁻¹ *
      ((ψT).character (Algebra.trace T K (ι X : K)) : ℂ) * gT) :
    ΔT = ΔF ^ n * gT / gF ^ n := by
  obtain ⟨h₁, h₂, h₃⟩ := character_power F E T K hK ξ ν ψ X
  rw [hT, hF, h₁, h₂, h₃, mul_pow, mul_right_comm _ (gF ^ n) gT,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hgF)]
  simp only [Units.val_pow_eq_pow_val, mul_pow, inv_pow]

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (π : Representation ℂ (Group3 F) V) (πT : Representation ℂ (Group3 T) V')

include hK in
/-- The Godement–Jacquet specialization of `lem:norm-pullback-local-constants`. -/
theorem epsilon_half (gF gT : ℂ) (hgF : gF ≠ 0)
    (hF : epsilon F (twist F π ν) ψ (1/2) =
      (ξ X : ℂ)⁻¹ * (ν (normUnits F E X) : ℂ)⁻¹ *
      (ψ.character (Algebra.trace F E (X:E)) : ℂ) * gF)
    (hT : epsilon T (twist T πT νT) ψT (1/2) =
      (ξT (ι X) : ℂ)⁻¹ * (νT (normUnits T K (ι X)) : ℂ)⁻¹ *
      ((ψT).character (Algebra.trace T K (ι X : K)) : ℂ) * gT) :
    epsilon T (twist T πT νT) ψT (1/2) =
      epsilon F (twist F π ν) ψ (1/2) ^ n * gT / gF ^ n :=
  conceptual F E T K hK ξ ν ψ X _ _ gF gT hgF hF hT

end Characters

section FourthPowers

theorem ratio_fourth (a : ℕ) (gF gT : ℂ) (hF : gF ^ 4 = 1) (hT : gT ^ 4 = 1) :
    (gT / gF ^ a) ^ 4 = 1 := by
  rw [div_pow, pow_right_comm gF, hF, hT, one_pow, div_one]

/-- Raising the pulled-back constant to the fourth power eliminates both
Gaussian factors. -/
theorem cancel_fourth (a : ℕ) (ΔF ΔT gF gT : ℂ) (hF : gF ^ 4 = 1) (hT : gT ^ 4 = 1)
    (h : ΔT = ΔF ^ a * gT / gF ^ a) : ΔT ^ 4 = (ΔF ^ 4) ^ a := by
  rw [h, mul_div_assoc, mul_pow, ratio_fourth a gF gT hF hT, mul_one, pow_right_comm]

end FourthPowers

end GL3LLC.NormPullbackConstants
