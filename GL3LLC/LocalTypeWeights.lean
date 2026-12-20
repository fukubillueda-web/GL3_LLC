import GL3LLC.LocalStrongPrimitive
import Mathlib.RepresentationTheory.Irreducible

/-!
# From the classical type to the last-layer trace

In the equal-conductor case absorb the twist into the parameter. Use
the strong cuspidality of the twisted type only on the matrix side.
The Galois-side label is constructed from minimality.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.LocalUnram

open RankThree ArtinTraceCharacter
open scoped Classical
noncomputable section

variable {G : Type} [Group G]

theorem fixed_zero (V : FDRep ℂ G) (hi : Representation.IsIrreducible V.ρ)
    (hd : 1 < Module.finrank ℂ V) (v : V) (hv : ∀ g, V.ρ g v = v) : v = 0 := by
  let W : Subrepresentation V.ρ := ⟨Submodule.span ℂ {v},by
    intro g w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))⟩
  rcases eq_bot_or_eq_top W with h|h
  · have h' : v ∈ W.toSubmodule := Submodule.subset_span (Set.mem_singleton v)
    rw [h] at h'
    exact h'
  · have h' : Submodule.span ℂ {v} = ⊤ := congrArg Subrepresentation.toSubmodule h
    by_contra hne
    have hle := finrank_span_singleton (K:=ℂ) hne
    rw [h',finrank_top] at hle
    exact hd.ne hle.symm

theorem no_fixed_matrix (V : FDRep ℂ G) (hi : Representation.IsIrreducible V.ρ)
    (hd : 1 < Module.finrank ℂ V) :
    ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ),
      (∀ g, V.character g = Matrix.trace (ρ g)) ∧ (∀ v, (∀ g, ρ g * v = v) → v = 0) := by
  let n := Module.finrank ℂ V
  let b := Module.finBasis ℂ V
  let ρ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp V.ρ
  refine ⟨n,ρ,fun g => LinearMap.trace_eq_matrix_trace ℂ b (V.ρ g),?_⟩
  intro v hv
  have hh (j : Fin n) : v.col j = 0 := by
    obtain ⟨x,hx⟩ := b.equivFun.surjective (v.col j)
    have hf (g : G) : V.ρ g x = x := by
      apply b.equivFun.injective
      rw [hx]
      change ⇑(b.repr (V.ρ g x)) = _
      rw [← LinearMap.toMatrix_mulVec_repr b b]
      change (ρ g).mulVec (b.equivFun x) = _
      rw [hx]
      exact congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.col j) (hv g)
    rw [← hx,fixed_zero V hi hd x hf,map_zero]
  exact Matrix.ext fun i j => congrFun (hh j) i

theorem dimension_gt (V : FDRep ℂ G) (q : ℕ) (hq : 1 < q)
    (hd : (Module.finrank ℂ V : ℂ) = dimension q 1) :
    1 < Module.finrank ℂ V := by
  have he : Module.finrank ℂ V = (q-1)*(q^2-1) := by
    apply Nat.cast_injective (R:=ℂ)
    rw [hd,dimension,Nat.cast_mul,Nat.cast_sub hq.le,
      Nat.cast_sub (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0)).le]
    simp
  rw [he]
  have hn : 4 ≤ q^2 := by nlinarith
  exact one_lt_mul_of_le_of_lt (by omega) (by omega)

variable {X : Type} [AddCommGroup X] {P : G → ℂ}

/-- A basis of simultaneous weight vectors with the indicated labels. -/
structure Weights (A : Layer X G P) (V : FDRep ℂ G) (good : X → Prop) where
  I : Type
  [fi : Fintype I]
  basis : Module.Basis I ℂ V
  label : I → X
  regular : ∀ i, good (label i)
  weight : ∀ i u, V.ρ (A.shift u) (basis i) =
    (A.pair (label i) (Multiplicative.ofAdd u) : ℂ)⁻¹ • basis i

attribute [instance] Weights.fi

variable {A : Layer X G P} {V : FDRep ℂ G} {good : X → Prop}

theorem pair_zero (A : Layer X G P) : A.pair 0 = 1 := by
  have he := A.additive 0 0
  rw [zero_add] at he
  exact mul_left_cancel (he.symm.trans (mul_one (A.pair 0)).symm)

def Weights.trace (B : Weights A V good) : Restriction A V.character 0 where
  I := B.I
  b := B.label
  coeff := fun g i => B.basis.repr (V.ρ g (B.basis i)) i
  expand := by
    intro g u
    rw [pair_zero,MonoidHom.one_apply,Units.val_one,inv_one,one_mul]
    change LinearMap.trace ℂ V (V.ρ (g * A.shift u)) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ B.basis,Matrix.trace,map_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Module.End.mul_apply,B.weight,map_smul,
      map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (χ : LocalQuasiCharData L) (hm : 1 < χ.conductor)
  (π : Lˣ) (hπ : ord L (π:L) = 1) (φ : LocalAddCharData L) (hφ : φ.conductor = 0)
  (Γ : AdmissibleGamma L χ φ) (hΓ : Γ.val = π^χ.conductor)

abbrev invUnit (t : Torus L χ) : ℂ := (quasiCharOnUnitQuotient χ t : ℂ)⁻¹

local notation "B" => Top.torusLayer L χ hm π hπ φ hφ Γ hΓ
local notation "l" => ResidueField L

def torusWeight (a : lˣ)
    (ha : Top.Label L χ.conductor hm π hπ φ χ.character a) :
    Restriction B (invUnit L χ) 0 where
  I := Unit
  b := fun _ => a
  coeff := fun t _ => invUnit L χ t
  expand := by
    intro t y
    rw [pair_zero,MonoidHom.one_apply,Units.val_one,inv_one,one_mul,Fintype.sum_unique]
    have hc := ha _ y (Top.unitLift_red L χ.conductor hm π hπ y)
    change invUnit L χ (t * unitFiltrationQuotientMk L (Nat.zero_le χ.conductor)
      ((unitGroupMulEquivRingOfIntegers L).symm
        (Top.unitLift L χ.conductor hm π hπ y))) =
        invUnit L χ t * (Top.character L χ.conductor hm π hπ φ ((a:l)*y) : ℂ)⁻¹
    rw [invUnit,invUnit,map_mul,quasiCharOnUnitQuotient_mk,hc,Units.val_mul,mul_inv]

end
end GL3LLC.LocalUnram
