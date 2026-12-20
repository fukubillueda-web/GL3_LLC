import GL3LLC.VectorTransitivity
import GL3LLC.IwahoriFieldIndex
import GL3LLC.AdaptedDimension
import GL3LLC.CubicParameter

/-!
# Dimensions of adapted cubic types

The dimension of the adapted character space is one at odd level and
the residue cardinality at even level. Its product with the relative index
of the inducing subgroup in the Iwahori normalizer has a single formula.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic IwahoriNormalizer GodementJacquet CompactLineCriterion
open Section17Supercuspidal ClassicalIntertwining

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m) (hm : 0 < m)

/-- The inducing subgroup of the cubic type at level `m`. -/
abbrev typeJ :=
  fieldLayer F A.E A.degree A.res A.pi A.uniformizer ((m+1)/2) (by omega)

theorem typeJ_le : A.typeJ hm ≤ K F :=
  fieldLayer_le_K F A.E A.degree A.res A.pi A.uniformizer _ _

theorem typeJ_index :
    (A.typeJ hm).relIndex (K F) =
      (residueCard F - 1)^2 * residueCard F ^ (2*((m+1)/2)-2) :=
  fieldLayer_index F A.E A.degree A.res A.pi A.uniformizer _ _

theorem typeJ_index_ne_zero : (A.typeJ hm).relIndex (K F) ≠ 0 := by
  rw [A.typeJ_index hm]
  have hq := one_lt_residueCard F
  have hpos : 0 < residueCard F - 1 := by omega
  have hpos' : 0 < residueCard F := by omega
  positivity

variable (hp : ¬ 3 ∣ m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (ha : A.IsAdapted ψ)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ) (ho : Occurs ρ A.H A.θ)

include hm hp hψ hchar ha hρ ho

theorem type_dim :
    Module.finrank ℂ (weightSpace ρ A.H A.θ) = if Even m then residueCard F else 1 := by
  apply (Nat.pow_left_inj (show 2 ≠ 0 by decide)).mp
  refine (adapted_dimension F A.E A.degree A.res A.pi A.uniformizer m hm hp ψ hψ hchar
    A.β A.order A.θ ha ρ hρ ho).trans ?_
  split_ifs with he
  · obtain ⟨h, he⟩ := he
    simp only [simpleGroup, show m / 2 + 1 = h + 1 by omega, show (m+1)/2 = h by omega]
    exact principalProduct_relIndex F A.E A.degree A.res A.pi A.uniformizer h (by omega) hchar
  · rw [Nat.even_iff] at he
    simp only [simpleGroup, show m / 2 + 1 = (m+1)/2 by omega, Subgroup.relIndex_self, one_pow]

theorem type_dim_product :
    (A.typeJ hm).relIndex (K F) * Module.finrank ℂ (weightSpace ρ A.H A.θ) =
      (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  rw [A.typeJ_index hm, A.type_dim hm hp ψ hψ hchar ha ρ hρ ho]
  split_ifs with he
  · rw [Nat.even_iff] at he
    rw [mul_assoc, ← pow_succ, show 2*((m+1)/2)-2+1 = m-1 by omega]
  · rw [Nat.even_iff] at he
    rw [mul_one, show 2*((m+1)/2)-2 = m-1 by omega]

end

end GL3LLC.CubicParameter
