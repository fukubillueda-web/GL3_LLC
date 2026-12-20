import GL3LLC.BoundaryOcticPairing

/-!
# Absence of a stable line in the boundary self-twist plane

A determinant-one map in dimension two with a nonzero fixed vector
has characteristic polynomial (X − 1)². In characteristic three its cube
is therefore the identity. A faithful group of order four acts freely
on the nonzero vectors, whereas a line has only two such vectors.
-/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.BoundaryNoStableLine

section Plane

variable {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 3) V]

private theorem cube_of_fixed (f : Module.End (ZMod 3) V)
    (hdim : Module.finrank (ZMod 3) V = 2) (hdet : LinearMap.det f = 1)
    (v : V) (hv : v ≠ 0) (hf : f v = v) : f^3 = 1 := by
  letI := Module.finite_of_finrank_pos (show 0 < Module.finrank (ZMod 3) V by omega)
  let b := Module.finBasisOfFinrankEq (ZMod 3) V hdim
  have hev : f.HasEigenvector 1 v :=
    Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [one_smul, hf]), hv⟩
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly f 1).mp
    (Module.End.hasEigenvalue_of_hasEigenvector hev)
  have hchar : f.charpoly = X^2 - C (LinearMap.toMatrix b b f).trace * X + 1 := by
    rw [← LinearMap.charpoly_toMatrix f b, Matrix.charpoly_fin_two,
      LinearMap.det_toMatrix, hdet, C_1]
  have ht : (LinearMap.toMatrix b b f).trace = 2 := by
    rw [IsRoot, hchar, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_one, eval_X, one_pow, mul_one] at hroot
    linear_combination -hroot
  have hs : f.charpoly = (X - 1)^2 := by
    rw [hchar, ht, map_ofNat]
    ring
  have hdiv : (X^3 - 1 : (ZMod 3)[X]) = (X - 1) * f.charpoly := by
    rw [hs, ← pow_succ', show 2+1 = (3:ℕ) by rfl, sub_pow_char (p := 3), one_pow]
  have ha := congrArg (aeval f) hdiv
  rw [map_sub, map_pow, aeval_X, map_one, map_mul, f.aeval_self_charpoly, mul_zero] at ha
  exact sub_eq_zero.mp ha

variable (L : G →* Module.End (ZMod 3) V) (hdim : Module.finrank (ZMod 3) V = 2)
  (hinj : Function.Injective L) (hdet : ∀ g, LinearMap.det (L g) = 1)
  (hcard : Nat.card G = 4) (v : V) (hv : v ≠ 0)

include hdim hinj hdet hcard hv

theorem fixed_imp_one (g : G) (h : L g v = v) : g = 1 := by
  have h₃ : g^3 = 1 := by
    apply hinj
    rw [map_pow, map_one, cube_of_fixed (L g) hdim (hdet g) v hv h]
  have h₄ : g ^ Nat.card G = 1 := pow_card_eq_one'
  rwa [hcard, show 4 = 3+1 from rfl, pow_succ, h₃, one_mul] at h₄

theorem orbit_injective : Function.Injective (fun g => L g v) := by
  intro g h he
  change L g v = L h v at he
  apply inv_mul_eq_one.mp
  apply fixed_imp_one L hdim hinj hdet hcard v hv
  rw [map_mul, Module.End.mul_apply, ← he, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply]

theorem no_stable_line : ¬ ∀ g, L g v = v ∨ L g v = -v := by
  classical
  intro h
  let f : G → ({v, -v} : Finset V) := fun g => ⟨L g v, by simpa using h g⟩
  have hi : Function.Injective f :=
    fun _ _ he => orbit_injective L hdim hinj hdet hcard v hv (congrArg Subtype.val he)
  have hc := Nat.card_le_card_of_injective f hi
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  exact (by decide : ¬ (4:ℕ) ≤ 2) (hc.trans Finset.card_le_two)

end Plane

open BoundaryOcticPlane BoundaryOcticPairing BoundaryResidueRootPlane
open BoundaryTameSplittingCompletion2

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [CharP (ResidueField F) 3]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ) : ℤ) : WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ) : ℤ) : WithTop ℤ))
  [Polynomial.IsSplittingField F T (integralBoundaryOctic s N)]
  (ℓ : T) (hℓ : ord T ℓ = (((ramificationIndex F T * m / 4 : ℕ) : ℤ) : WithTop ℤ))
  [Module.Finite F T] [IsGalois F T] [CharP (ResidueField T) 3]
  (hdeg : Module.finrank F T = 4)

local notation "S₀" => scaledS F T m N s hN hs ℓ hℓ
local notation "B₀" => scaledB F T m N s hN hs ℓ hℓ

local notation "L" => planeAction F T m N s hN hs ℓ hℓ

include hdeg in
theorem plane_no_stable_line (v : boundaryRootModule S₀ B₀) (hv : v ≠ 0) :
    ¬ ∀ g, L g v = v ∨ L g v = -v :=
  no_stable_line L (BoundaryOcticPlane.finrank F T m N s hN hs ℓ hℓ)
    (planeAction_injective F T m N s hN hs ℓ hℓ)
    (fun g => planeAction_det F T m N s hN hs ℓ hℓ g)
    ((IsGalois.card_aut_eq_finrank F T).trans hdeg) v hv

end GL3LLC.BoundaryNoStableLine
