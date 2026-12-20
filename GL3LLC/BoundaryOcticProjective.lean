import GL3LLC.BoundaryOcticPlane
import GL3LLC.BoundaryOcticLines
import GL3LLC.BoundaryOcticSplitting

/-!
# Lines of the octic splitting plane

Use any element of order em/4 to identify the graded piece with the
residue field. The four projective coordinates are precisely the roots
of the scaled quartic, each represented by a pair of opposite digits.
-/

open Polynomial LanglandsFirstMainLemma

namespace GL3LLC.BoundaryOcticPlane

open BoundaryOcticLines BoundaryConstruction BoundaryTameDescent
open BoundaryTameSplittingCompletion2 BoundaryResidueRootPlane

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [CharP (ResidueField F) 3]
  [CharP (ResidueField T) 3]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  [IsSplittingField F T (integralBoundaryOctic s N)]
  (ℓ : T) (hℓ : ord T ℓ = (((ramificationIndex F T * m / 4 : ℕ):ℤ):WithTop ℤ))

local notation "R" => Polynomial.rootSet (integralBoundaryOctic s N) T
local notation "D" => digit F T m N s hN hs ℓ hℓ
local notation "S₀" => scaledS F T m N s hN hs ℓ hℓ
local notation "B₀" => scaledB F T m N s hN hs ℓ hℓ

theorem projective :
    Module.finrank (ZMod 3) (boundaryRootModule S₀ B₀) = 2 ∧
    Nat.card ((boundaryQuartic S₀ B₀).rootSet (ResidueField T)) = 4 ∧
    (boundaryQuartic S₀ B₀).Splits ∧
    (∀ u : ResidueField T, u ∈ (boundaryQuartic S₀ B₀).rootSet (ResidueField T) ↔
      ∃ x : R, u = S₀ + (D x)^2) ∧
    ∀ x y : R, S₀ + (D x)^2 = S₀ + (D y)^2 ↔ x = y ∨ D x = - D y := by
  have hB := scaledB_ne_zero F T m N s hN hs ℓ hℓ
  have hsp := splits F T m N s hN hs ℓ hℓ
  let f := digitEquiv F T m N s hN hs ℓ hℓ
  refine ⟨finrank F T m N s hN hs ℓ hℓ,quartic_card _ _ hB hsp,
    quartic_splits _ _ hB hsp,?_,?_⟩
  · intro u
    rw [mem_quartic_iff _ _ hB hsp]
    constructor
    · rintro ⟨z,hz,h0,rfl⟩
      obtain ⟨x,hx⟩ := f.surjective ⟨z,hz,h0⟩
      have he : D x = z := congrArg Subtype.val hx
      exact ⟨x,by rw [he]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨D x,(f x).property.1,(f x).property.2,rfl⟩
  · intro x y
    rw [same_line_iff, (digit_injective F T m N s hN hs ℓ hℓ).eq_iff]

include hN hs in
/-- A scale exists for the splitting field itself. -/
theorem exists_projective :
    ∃ (w : T) (hw : ord T w = (((ramificationIndex F T * m / 4:ℕ):ℤ):WithTop ℤ)),
      let U := scaledS F T m N s hN hs w hw
      let B := scaledB F T m N s hN hs w hw
      let f := digit F T m N s hN hs w hw
      Module.finrank (ZMod 3) (boundaryRootModule U B) = 2 ∧
      Nat.card ((boundaryQuartic U B).rootSet (ResidueField T)) = 4 ∧
      (boundaryQuartic U B).Splits ∧
      (∀ u : ResidueField T, u ∈ (boundaryQuartic U B).rootSet (ResidueField T) ↔
        ∃ x : R, u = U + (f x)^2) ∧
      ∀ x y : R, U + (f x)^2 = U + (f y)^2 ↔ x = y ∨ f x = - f y := by
  obtain ⟨a,ha⟩ := exists_ord_eq T ((ramificationIndex F T * m / 4:ℕ):ℤ)
  exact ⟨a,ha,projective F T m N s hN hs a ha⟩

end GL3LLC.BoundaryOcticPlane
