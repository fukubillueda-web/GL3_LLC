import GL3LLC.LocalUnramMatrix
import GL3LLC.RankThreeAdditive
import Mathlib.RingTheory.LocalRing.Quotient
import GL3LLC.CloseFieldData

/-!
# Godement–Jacquet on the scalar shells of a compact coefficient

We use the local functional equation for arbitrary test functions on the
finite group, extended by zero off K. The coefficient is any finite sum of
matrix coefficients supported in the center times K. No type or inducing
character occurs in the functional equation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram

open GodementJacquet RankThree
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

abbrev R (M : ℕ) :=
  ringOfIntegers F ⧸ (IsLocalRing.maximalIdeal (ringOfIntegers F)) ^ M

abbrev GM (M : ℕ) := Matrix.GeneralLinearGroup (Fin 3) (R F M)

abbrev K := Matrix.GeneralLinearGroup (Fin 3) (ringOfIntegers F)

scoped instance finiteGM (M : ℕ) : Fintype (GM F M) := by
  letI : Finite (IsLocalRing.ResidueField (ringOfIntegers F)) := by
    letI := residueFieldFintype F
    exact inferInstanceAs (Finite (ResidueField F))
  letI : Finite (R F M) := IsLocalRing.finite_quotient_iff.mpr ⟨M, le_rfl⟩
  exact Fintype.ofFinite _

def reduce (M : ℕ) : K F →* GM F M := Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _)

def includeK : K F →* Group3 F := Matrix.GeneralLinearGroup.map (ringOfIntegers F).subtype

def scalar : Fˣ →* Group3 F :=
  Units.map (algebraMap F (Mat F)).toMonoidHom

/-- The restriction to K of f(g⁻¹), together with compact support modulo
the center. A finite combination is used because the type trace is a sum
of diagonal coefficients. -/
def CompactCoefficient (a : AutoClass F) {M : ℕ} (χ : GM F M → ℂ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → Group3 F → ℂ),
    (∀ i, IsCoefficient F a.out.rep (f i)) ∧
    (∀ g, (∑ i, f i g) ≠ 0 → ∃ (u : Fˣ) (k : K F), g = scalar F u * includeK F k) ∧
    ∀ k, ∑ i, f i (includeK F k)⁻¹ = χ (reduce F M k)

/-- Choose a lift of the trace. At conductor zero the top matrix phase
is insensitive to changing the lift by p^M. -/
def matrixPhase (M : ℕ) (π : Fˣ) (ψ : LocalAddCharData F) (n : ℕ)
    (g : GM F M) : ℂ :=
  let x : ringOfIntegers F := (Ideal.Quotient.mk_surjective g.val.trace).choose
  ψ.character (((π : F)^n * (x : F)) / (π : F)^M)

/-- The unscaled finite Fourier pairing on the nth scalar shell. -/
def dual {M : ℕ} (P : ℕ → GM F M → ℂ) (Φ χ : GM F M → ℂ) (n : ℕ) : ℂ :=
  ∑ g, (∑ x, Φ x * P n (x*g)) * χ g

end
end GL3LLC.LocalUnram
