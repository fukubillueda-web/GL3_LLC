import GL3LLC.LocalWeil

/-!
# Classical Weil-group inputs

These are the field-independent structure and reciprocity results of
local class field theory. All groups below are the subgroups of absolute
Galois groups defined in LocalWeil. No induced representation, ramification
bound, local constant or identity specific to degree three is an input.

* Tate, Number theoretic background, §§1.1 and 1.4.1, especially p. 6.
  W is dense in the absolute Galois group, with open inertia and
  geometric reciprocity. https://ncatlab.org/nlab/files/TateNumberTheory.pdf
  For the p-adic case see also Bruin and Kret, Galois Representations
  and Automorphic Forms, Definition 3.39 and pp. 83–84.
  https://pub.math.leidenuniv.nl/~bruinpj/GaloisReps.pdf
* Birkbeck, On the Langlands Correspondence for Algebraic Tori, §4,
  pp. 31–32, https://www.ma.imperial.ac.uk/~buzzard/MSRI/lang2.pdf .
  In particular the Weil group over a finite separable subfield is the
  inverse image of the subgroup fixing it.
* Sharifi, Algebraic Number Theory, Proposition 9.2.7 (restriction and
  norm, transfer and inclusion), in the convention with both reciprocal
  maps inverted. https://www.math.ucla.edu/~sharifi/notes/algnum-ch09.html
  Langlands, On the Functional Equation of the Artin L-functions, §1 and
  §5, p. 17, gives the coset expression for transfer. Switching to left
  cosets uses the inverse representatives and the inverse group element.
  https://publications.ias.edu/sites/default/files/on-the-functional-equation-of-the-artin-l-functions_rpl_6.pdf
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

noncomputable section

open ClassicalArtinLocalConstants MonomialInduction

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Inverse geometric reciprocity after projection to the topological
abelianization. This fixes the convention for all subsequent characters. -/
axiom recMap (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : W F →* Fˣ

def lift (χ : ContinuousQuasiChar F) : W F →* ℂˣ :=
  χ.toMonoidHom.comp (recMap F)

/-- Local reciprocity is onto, and identifies continuous complex
quasi-characters with the smooth characters of W. -/
axiom reciprocity :
    Function.Surjective (recMap F) ∧
    ∀ φ : W F →* ℂˣ, smoothChar F φ ↔ ∃ χ : ContinuousQuasiChar F, lift F χ = φ

@[simp] theorem lift_apply (χ : ContinuousQuasiChar F) (g : W F) :
    lift F χ g = χ (recMap F g) := rfl

@[simp] theorem lift_one : lift F 1 = 1 := rfl

@[simp] theorem lift_mul (χ ν : ContinuousQuasiChar F) :
    lift F (χ * ν) = lift F χ * lift F ν := rfl

theorem lift_injective : Function.Injective (lift F) := by
  intro χ η h
  apply ContinuousMonoidHom.ext
  intro t
  obtain ⟨g, rfl⟩ := (reciprocity F).1 t
  exact DFunLike.congr_fun h g

theorem smooth_lift (χ : ContinuousQuasiChar F) : smoothChar F (lift F χ) :=
  ((reciprocity F).2 _).mpr ⟨χ, rfl⟩

/-- Density of W in the Krull topology gives surjectivity at each
finite Galois quotient, for any chosen embedding. -/
axiom projection_surjective
    (L : Type) [Field L] [Algebra F L] [Module.Finite F L] [IsGalois F L]
    (j : L →ₐ[F] AlgebraicClosure F) :
    Function.Surjective (projection F L j)

/-- The finite reciprocity map is the image of the absolute one. -/
axiom finite_reciprocity
    (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field L] [Algebra F L]
    [Module.Finite F L] [IsGalois F L]
    (j : L →ₐ[F] AlgebraicClosure F) (g : W F) :
    langlandsFiniteReciprocity F L (recMap F g) =
      Abelianization.of (projection F L j g)

theorem lift_finite
    (L : Type) [Field L] [Algebra F L] [Module.Finite F L] [IsGalois F L]
    (j : L →ₐ[F] AlgebraicClosure F) (χ : (L ≃ₐ[F] L) →* ℂˣ) :
    lift F (reciprocityCharacter F L χ) = χ.comp (projection F L j) := by
  apply MonoidHom.ext
  intro g
  change Abelianization.lift χ (langlandsFiniteReciprocity F L (recMap F g)) = _
  rw [finite_reciprocity F L j]
  rfl

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The defining open subgroup property for a finite separable extension.
The choice of absolute closures and their identification is explicit. -/
axiom inclusion_exists
    (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
    (σ : AlgebraicClosure E ≃ₐ[F] AlgebraicClosure F) :
    ∃ i : W E →* W F,
      (∀ h z, (i h).val (σ z) = σ (h.val z)) ∧
      ∀ g : W F, (∀ t : E, g.val (σ (algebraMap E (AlgebraicClosure E) t)) =
        σ (algebraMap E (AlgebraicClosure E) t)) → ∃ h, i h = g

def closureEquiv : AlgebraicClosure E ≃ₐ[F] AlgebraicClosure F := by
  letI : IsAlgClosure F (AlgebraicClosure E) := IsAlgClosure.ofAlgebraic F E _
  exact IsAlgClosure.equiv F _ _

def inclusion : W E →* W F :=
  (inclusion_exists F E (closureEquiv F E)).choose

theorem inclusion_apply (h : W E) (z : AlgebraicClosure E) :
    (inclusion F E h).val (closureEquiv F E z) = closureEquiv F E (h.val z) :=
  (inclusion_exists F E (closureEquiv F E)).choose_spec.1 h z

theorem inclusion_injective : Function.Injective (inclusion F E) := by
  intro g h hg
  apply Subtype.ext
  ext z
  apply (closureEquiv F E).injective
  rw [← inclusion_apply, ← inclusion_apply, hg]

theorem in_range_iff (g : W F) :
    (∃ h, inclusion F E h = g) ↔
    ∀ t : E, g.val (closureEquiv F E (algebraMap E (AlgebraicClosure E) t)) =
      closureEquiv F E (algebraMap E (AlgebraicClosure E) t) := by
  refine ⟨?_, (inclusion_exists F E (closureEquiv F E)).choose_spec.2 g⟩
  rintro ⟨h, rfl⟩ t
  rw [inclusion_apply, AlgEquiv.commutes]

/-- The restriction square for local reciprocity. -/
axiom recMap_inclusion (h : W E) :
    recMap F (inclusion F E h) = normUnits F E (recMap E h)

/-- The transfer square for local reciprocity, in any finite coset frame
for the specified inclusion. The product is in the abelian group Eˣ. -/
axiom recMap_transfer {X : Type} [Fintype X] [MulAction (W F) X]
    (D : Frame (W F) (W E) X) (hi : D.i = inclusion F E) (g : W F) :
    (∏ y, recMap E (D.cocycle g y)) =
      Units.map (algebraMap F E).toMonoidHom (recMap F g)

theorem lift_compNorm [IsTopologicalRing F] [IsModuleTopology F E]
    (ν : ContinuousQuasiChar F) :
    lift E (ν.compNorm) = (lift F ν).comp (inclusion F E) := by
  apply MonoidHom.ext
  intro h
  rw [MonoidHom.comp_apply, lift_apply, lift_apply, recMap_inclusion,
    ContinuousQuasiChar.compNorm_apply]

end
end GL3LLC.LocalWeil
