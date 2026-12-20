import GL3LLC.BoundaryResidueAction
import GL3LLC.StrictResidueCharacter
import GL3LLC.ArtinTraceCharacter

/-!
# Reduction of the local trace

For a finite Galois extension, the conjugates of an integral element
reduce to the residue conjugates, each repeated with multiplicity equal
to the ramification index. This identifies the trace character on the
ring of integers in `lem:boundary-norm-pullback`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryTraceResidue

open BoundaryResidueAction ResidualCharThree CubicResidueData ArtinTraceCharacter

private theorem sum_action {G H M : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [AddCommMonoid M] (φ : G →* H) (hs : Function.Surjective φ) (e : ℕ)
    (he : Nat.card G = e * Nat.card H) (f : H → M) :
    ∑ g : G, f (φ g) = e • ∑ h : H, f h := by
  classical
  have hker : Nat.card φ.ker = e := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H from Nat.card_pos)
    have h := φ.ker.card_mul_index
    rwa [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top, he] at h
  rw [← Fintype.sum_fiberwise φ (fun g => f (φ g)), Finset.smul_sum]
  apply Fintype.sum_congr
  intro h
  obtain ⟨g, rfl⟩ := hs h
  have hc : Fintype.card {a : G // φ a = φ g} = e := by
    rw [← Nat.card_eq_fintype_card, ← hker]
    exact Nat.card_congr (φ.fiberEquivKer g)
  calc
    _ = ∑ _ : {a : G // φ a = φ g}, f (φ g) :=
      Fintype.sum_congr _ _ (fun a => congrArg f a.property)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hc]

variable (F T : Type*) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]

local notation "kF" => ResidueField F
local notation "kT" => ResidueField T

/-- The residue extension uses precisely the reduction of the local embedding. -/
noncomputable def residueTrace (z : kT) : kF :=
  letI : Algebra kF kT := (extensionResidueMap F T).toAlgebra
  Algebra.trace kF kT z

omit [IsGalois F T] in
theorem exists_trace (x : ringOfIntegers T) :
    ∃ a : ringOfIntegers F, (a:F) = Algebra.trace F T (x:T) :=
  ⟨integralTrace F T x, coe_integralTrace F T x⟩

omit [IsGalois F T] [Module.Finite F T] in
/-- Degree of the residue extension computed with its canonical action. -/
theorem residue_card :
    letI : Algebra kF kT := (extensionResidueMap F T).toAlgebra
    Nat.card Gal(kT/kF) = residueDegree F T := by
  have hcard : Nat.card kT = Nat.card kF ^ residueDegree F T := by
    rw [residueDegree_eq_finrank_residueField]
    exact Module.natCard_eq_pow_finrank
  letI : Algebra kF kT := (extensionResidueMap F T).toAlgebra
  letI : Module kF kT := Algebra.toModule
  apply Nat.pow_right_injective (show 2 ≤ Nat.card kF from Finite.one_lt_card)
  dsimp only
  rw [← hcard, IsGalois.card_aut_eq_finrank]
  exact Module.natCard_eq_pow_finrank.symm

/-- Reduction of the field trace with its exact ramification multiplier. -/
theorem residue_trace (x : ringOfIntegers T) (a : ringOfIntegers F)
    (ha : (a:F) = Algebra.trace F T (x:T)) :
    residueMap F a = ramificationIndex F T • residueTrace F T (residueMap T x) := by
  letI : Algebra kF kT := (extensionResidueMap F T).toAlgebra
  letI : Module kF kT := Algebra.toModule
  have hcard : Nat.card Gal(T/F) = ramificationIndex F T * Nat.card Gal(kT/kF) := by
    rw [residue_card F T, IsGalois.card_aut_eq_finrank, finrank_eq_ramificationIndex_mul_residueDegree]
  have he : algebraMap (ringOfIntegers F) (ringOfIntegers T) a =
      ∑ g : Gal(T/F), galoisIntegerEquiv F T g x := by
    apply Subtype.ext
    change algebraMap F T (a:F) =
      (ringOfIntegers T).subtype (∑ g : Gal(T/F), galoisIntegerEquiv F T g x)
    rw [ha, trace_eq_sum_automorphisms, map_sum]
    rfl
  apply (extensionResidueMap F T).injective
  have hbase : extensionResidueMap F T (residueMap F a) =
      residueMap T (algebraMap (ringOfIntegers F) (ringOfIntegers T) a) :=
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation T) a
  rw [hbase, he, map_sum, map_nsmul]
  change ∑ g : Gal(T/F), action F T g (residueMap T x) =
    ramificationIndex F T • algebraMap kF kT (Algebra.trace kF kT (residueMap T x))
  rw [trace_eq_sum_automorphisms]
  exact sum_action (action F T) (action_surjective F T) _ hcard
    (fun g : Gal(kT/kF) => g (residueMap T x))

variable [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]

omit [Module.Finite F T] [IsGalois F T] in
theorem absolute_residue_trace (z : kT) (e : ℕ) :
    absoluteTraceThree kF (e • residueTrace F T z) =
      absoluteTraceThree kT ((e:kT) * z) := by
  letI : Algebra kF kT := (extensionResidueMap F T).toAlgebra
  letI : Module kF kT := Algebra.toModule
  letI : Algebra (ZMod 3) kF := ZMod.algebra kF 3
  letI : Algebra (ZMod 3) kT := ZMod.algebra kT 3
  letI : IsScalarTower (ZMod 3) kF kT := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [← nsmul_eq_mul, map_nsmul, map_nsmul]
  exact congrArg (fun t : ZMod 3 => e • t) (Algebra.trace_trace
    (R := ZMod 3) (S := kF) (T := kT) z)

/-- The trace pullback of the normalized character on the base integer
ring has the residue character scaled by the ramification index. -/
theorem trace_character (ψ : LocalAddCharData F) (hψ₀ : NormalizedPsi F ψ)
    (x : ringOfIntegers T) :
    (traceAddCharData F T ψ).character (x:T) =
      absoluteTraceAddCharThreeUnits kT standardPsi0
        ((ramificationIndex F T : kT) * residueMap T x) := by
  letI := residueFieldFintype F
  obtain ⟨a, ha⟩ := exists_trace F T x
  rw [traceAddCharData_apply, ← ha]
  apply Units.ext
  rw [hψ₀ a, residue_trace F T x a ha, absoluteTraceAddCharThree_apply,
    absolute_residue_trace]
  rfl

end GL3LLC.BoundaryTraceResidue
