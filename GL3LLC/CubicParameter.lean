import GL3LLC.AdaptedExhaustion

/-!
# Cubic simple characters in varying parameter fields

We present multiplication matrices in the reverse power basis of the
chosen uniformizer. A second presentation of the same simple character
comes with the simultaneous change of coordinates for the order, the
subgroup, and the values of the character. In particular, occurrence in
a representation is preserved without changing the representation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open GodementJacquet AutomorphicCubic CubicIwahoriBasis Section17IwahoriPowers
open CompactLineCriterion

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The field, element and character. Simplicity, adaptedness and
separability are separate predicates. -/
structure CubicParameter (m : ℕ) where
  E : Type
  [fieldE : Field E]
  [valE : ValuativeRel E]
  [topE : TopologicalSpace E]
  [localE : IsNonarchimedeanLocalField E]
  [alg : Algebra F E]
  [extendsVal : ValuativeExtension F E]
  [finiteE : Module.Finite F E]
  degree : Module.finrank F E = 3
  res : residueDegree F E = 1
  pi : ringOfIntegers E
  uniformizer : (ValuativeRel.valuation E).IsUniformizer (pi : E)
  β : E
  order : ord E β = ((-(m : ℤ)) : WithTop ℤ)
  θ : simpleGroup F E degree res pi uniformizer m →* ℂˣ

namespace CubicParameter

attribute [instance] fieldE valE topE localE alg extendsVal finiteE

variable {F} {m : ℕ} (A D : CubicParameter F m)

abbrev H := simpleGroup F A.E A.degree A.res A.pi A.uniformizer m
abbrev unitEmb := embUnit F A.E A.degree A.res A.pi A.uniformizer
abbrev matrix := emb F A.E A.degree A.res A.pi A.uniformizer A.β

abbrev IsSimple (ψ : LocalAddCharData F) : Prop :=
  Simple F A.E A.degree A.res A.pi A.uniformizer m ψ A.β A.θ

abbrev IsAdapted (ψ : LocalAddCharData F) : Prop :=
  SimpleAdapted F A.E A.degree A.res A.pi A.uniformizer m ψ A.β A.θ

abbrev PrincipalValue (u : A.Eˣ) (hu : u ∈ unitFiltration A.E 1) : ℂˣ :=
  A.θ ⟨A.unitEmb u, principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer m u hu⟩

def HasDifferent (w : ℕ) : Prop :=
  ord A.E (Polynomial.aeval (A.pi : A.E) (Polynomial.derivative
    (minpoly F (A.pi : A.E)))) = (((w : ℤ) + 2) : WithTop ℤ)

def Quadratic (ψ : LocalAddCharData F) (j : ℕ) : Prop :=
  ∀ (u : A.Eˣ), u ∈ unitFiltration A.E j → ∀ hu : u ∈ unitFiltration A.E 1,
    A.PrincipalValue u hu =
      ψ.character (Algebra.trace F A.E (A.β * ((u : A.E) - 1 - ((u : A.E) - 1)^2 / 2)))

/-- Coordinate transport from D's basis to A's basis. -/
def SameAt (g : Group3 F) : Prop :=
  (∀ (r : ℤ) (X : Mat F), InIwahoriPower F r X ↔
    InIwahoriPower F r (g.val * X * (g⁻¹).val)) ∧
  (∀ k : Group3 F, k ∈ D.H ↔ g*k*g⁻¹ ∈ A.H) ∧
  ∀ (k : Group3 F) (hk : k ∈ D.H) (hk' : g*k*g⁻¹ ∈ A.H),
    D.θ ⟨k,hk⟩ = A.θ ⟨g*k*g⁻¹,hk'⟩

def Same : Prop := ∃ g : Group3 F, A.SameAt D g

theorem same_refl : A.Same A := by
  refine ⟨1, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro k hk hk'
    exact congrArg A.θ (Subtype.ext (by simp))

theorem same_trans (B : CubicParameter F m) (h : A.Same D) (h' : D.Same B) : A.Same B := by
  obtain ⟨g, hg, hgH, hgθ⟩ := h
  obtain ⟨k, hk, hkH, hkθ⟩ := h'
  refine ⟨g*k, ?_, ?_, ?_⟩
  · intro r X
    rw [hk r X, hg r (k.val * X * (k⁻¹).val), mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  · intro x
    rw [hkH x, hgH (k*x*k⁻¹), mul_inv_rev]
    simp only [mul_assoc]
  · intro x hx hx'
    have hD := (hkH x).mp hx
    rw [hkθ x hx hD, hgθ _ hD ((hgH _).mp hD)]
    exact congrArg A.θ (Subtype.ext (by simp only [mul_inv_rev, mul_assoc]))

theorem occurs_of_same {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Group3 F) V) (h : A.Same D) (hocc : Occurs ρ A.H A.θ) :
    Occurs ρ D.H D.θ := by
  obtain ⟨g, _, he, ht⟩ := h
  obtain ⟨v, hv, hθ⟩ := hocc
  refine ⟨ρ g⁻¹ v, ?_, ?_⟩
  · intro hz
    have heq := congrArg (ρ g) hz
    rw [map_zero, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at heq
    exact hv heq
  · rintro ⟨k,hk⟩
    have hk' := (he k).mp hk
    rw [ht k hk hk', ← map_smul, ← hθ ⟨_,hk'⟩]
    simp only [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel_left]

end CubicParameter
end
end GL3LLC
