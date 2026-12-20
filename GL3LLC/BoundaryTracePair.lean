import GL3LLC.BoundaryParameter
import GL3LLC.BoundaryPrincipalProduct

/-!
# The middle layer of the boundary character

The restriction to the new field is initially computed using the old
adapted parameter. The difference of trace phases factors through
the last residue layer of the correction character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers AutomorphicCubic
open IwahoriUnits IwahoriPlaneField Section17StratumConjugation
open CubicResidueData ResidualCharThree ArtinTraceCharacter

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (h : ℕ) (hh : 0 < h) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (g : Group3 F) (hAD : A.SameAt D g) (ha : A.IsAdapted ψ)
  (hc : InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix))

include hh hm hAD ha in
theorem boundary_theta (u : D.Eˣ) (hu : u ∈ unitFiltration D.E h)
    (hu' : u ∈ unitFiltration D.E 1) :
    D.PrincipalValue u hu' =
      ψ.character (A.matrix * D.embedAt g ((u:D.E)-1)).trace := by
  have huH := principal_mem_simple F D.E D.degree D.res D.pi D.uniformizer m u hu'
  have huU := (embUnit_mem_U_iff F D.E D.degree D.res D.pi D.uniformizer h hh u).mpr hu
  have ht := (hAD.2.1 _).mp huH
  have hval := ha.2 h hh hm _ ht ((conj_U g hAD.1 _ _ _).mp huU)
  refine (hAD.2.2 _ huH ht).trans ?_
  rw [hval, map_sub, map_one, embedAt_apply]
  rfl

/-- The linear error phase on a displacement in the new field. -/
noncomputable def boundaryError (x : D.E) : F :=
  ((D.embedAt g D.β - A.matrix) * D.embedAt g x).trace

include hh hm hAD ha in
theorem boundary_product_of_error (k : ContinuousQuasiChar D.E) (u : D.Eˣ)
    (hu : u ∈ unitFiltration D.E h) (hu' : u ∈ unitFiltration D.E 1)
    (hk : k u = ψ.character (A.boundaryError D g ((u:D.E)-1))) :
    D.principalProduct k ⟨u, hu'⟩ =
      ψ.character (Algebra.trace F D.E (D.β * ((u:D.E)-1))) := by
  change D.PrincipalValue u hu' * k u = _
  rw [A.boundary_theta D ψ h hh hm g hAD ha u hu hu', hk,
    ← ContinuousAddChar.map_add_eq_mul, boundaryError, sub_mul,
    Matrix.trace_sub, add_sub_cancel, ← map_mul, embedAt_apply,
    Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, trace_emb]

include hψ hAD hc in
theorem boundary_error_congr (u v : D.Eˣ) (hv : v ∈ unitFiltration D.E h)
    (huv : u / v ∈ unitFiltration D.E (h+1)) :
    ψ.character (A.boundaryError D g ((u:D.E)-1)) =
      ψ.character (A.boundaryError D g ((v:D.E)-1)) := by
  have hdiff : (u:D.E) - (v:D.E) ∈ lattice D.E ((h:ℤ)+1) := by
    have hq := (mem_unitFiltration_succ_iff_sub_mem_lattice D.E h (u/v)).mp huv
    have hv0 : (v:D.E) ∈ lattice D.E 0 := by
      rw [mem_lattice, (mem_unitGroup_iff_ord_eq_zero D.E v).mp
        (unitFiltration_le_unitGroup D.E h hv)]
      exact le_rfl
    have hx := mul_mem_lattice D.E hq hv0
    rw [add_zero, sub_mul, one_mul, ← Units.val_mul, div_mul_cancel] at hx
    simpa only [Nat.cast_add, Nat.cast_one] using hx
  have hl := IwahoriTraceDual.mul_mem F hc ((hAD.layer _ _).mpr hdiff)
  rw [show -(h:ℤ) + (h + 1) = 1 by omega] at hl
  have hzero := (ψ.trivialOnLattice_iff 1).mpr (by omega) _ (IwahoriTraceDual.trace_mem F hl)
  have ht : A.boundaryError D g ((u:D.E)-1) = A.boundaryError D g ((u:D.E)-(v:D.E)) +
      A.boundaryError D g ((v:D.E)-1) := by
    unfold boundaryError
    rw [← Matrix.trace_add, ← mul_add, ← map_add, sub_add_sub_cancel]
  rw [ht, ContinuousAddChar.map_add_eq_mul, show ψ.character
    (A.boundaryError D g ((u:D.E)-(v:D.E))) = 1 from hzero, one_mul]

variable [CharZero F] [CharP (ResidueField F) 3] (hψ₀ : NormalizedPsi F ψ)
  (N s₀ s₁ : F) (heq : D.Depressed N s₁)
  (hmix : (A.matrix * D.embedAt g D.β).trace = -(s₀+s₁))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (v₀ : ringOfIntegers F) (hv₀ : (v₀:F) = s₀ * (ϖ:F)^h)
  (y : ResidueField F) (hs₁ : s₁ = liftSecond h ϖ y)

omit [CharP (ResidueField F) 3] in
include hp heq hmix in
theorem boundary_error_scalar (t : F) :
    A.boundaryError D g (algebraMap F D.E t * D.β) = t * (s₀-s₁) := by
  have htr : (D.embedAt g D.β * D.embedAt g D.β).trace = -2*s₁ := by
    rw [← pow_two, ← map_pow, embedAt_apply, Matrix.trace_mul_comm, ← mul_assoc,
      Units.inv_mul, one_mul, trace_emb]
    exact D.depressed_trace_sq hp N s₁ heq
  rw [boundaryError, ← Algebra.smul_def, map_smul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, sub_mul, Matrix.trace_sub, htr, hmix]
  ring

include hp heq hmix hψ₀ hϖ hv₀ hs₁ in
theorem boundary_error_digit (z : ringOfIntegers F) :
    ψ.character (A.boundaryError D g (algebraMap F D.E ((z:F) * (ϖ:F)^h) * D.β)) =
      absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0
        (residueMap F z * (residueMap F v₀ - y)) := by
  rw [A.boundary_error_scalar D hp g N s₀ s₁ heq hmix]
  have hv : (z:F) * (ϖ:F)^h * (s₀-s₁) =
      ((z * (v₀-teichmuller F y) : ringOfIntegers F) : F) := by
    change _ = (z:F) * ((v₀:F) - (teichmuller F y : F))
    rw [hv₀, hs₁, liftSecond, zpow_neg, zpow_natCast]
    field_simp [hϖ.ne_zero]
  rw [hv]
  apply Units.ext
  rw [hψ₀, map_mul, map_sub, residueMap_teichmuller]
  rfl

end GL3LLC.CubicParameter
