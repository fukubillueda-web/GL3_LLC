import GL3LLC.CyclicCubicQuotient
import GL3LLC.IwahoriDeterminantPhase
import GL3LLC.BoundaryPrimedQuartic
import GL3LLC.BoundaryTwistDigits

/-!
# Character transport and equivariance of the leading digits

Precomposition by a field automorphism preserves unit filtrations and
conductors. For an invariant additive character, the linearizer transforms
by the inverse automorphism. The change of uniformizer in its leading
digit is precisely the scalar in the octic plane action.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryCharacterAction

open BoundaryOcticPlane BoundaryTameSplittingCompletion2 BoundaryResidueRootPlane
open IwahoriDeterminantPhase

section Pull

variable {F T : Type} [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  (g : T ≃ₐ[F] T)

local notation "G" => Units.map g.toAlgHom.toMonoidHom

theorem unit_mem_iff (n : ℕ) (u : Tˣ) :
    G u ∈ unitFiltration T n ↔ u ∈ unitFiltration T n := by
  cases n with
  | zero =>
    rw [unitFiltration_zero, mem_unitGroup_iff_ord_eq_zero, mem_unitGroup_iff_ord_eq_zero]
    exact congrArg (· = 0) (ord_galoisConjugate F T g (u:T)) |> Iff.of_eq
  | succ n =>
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, mem_unitFiltration_succ_iff_sub_mem_lattice,
      mem_lattice, mem_lattice]
    change _ ≤ ord T (g (u:T) - 1) ↔ _
    rw [← map_one g, ← map_sub, ord_galoisConjugate F T g, map_one g]

private noncomputable def precomp (χ : ContinuousQuasiChar T) : ContinuousQuasiChar T :=
  χ.comp ⟨G, CyclicCubicQuotient.units_continuous g⟩

private theorem precomp_symm (χ : ContinuousQuasiChar T) : precomp g.symm (precomp g χ) = χ := by
  apply ContinuousMonoidHom.ext
  intro u
  change χ (G (Units.map g.symm.toAlgHom.toMonoidHom u)) = χ u
  exact congrArg χ (Units.ext (g.apply_symm_apply (u:T)))

/-- Pull back by the indicated automorphism itself. -/
noncomputable def pull : ContinuousQuasiChar T ≃* ContinuousQuasiChar T where
  toFun := precomp g
  invFun := precomp g.symm
  left_inv := precomp_symm g
  right_inv := precomp_symm g.symm
  map_mul' := by intro χ χ'; rfl

@[simp] theorem pull_apply (η : ContinuousQuasiChar T) (x : Tˣ) :
    pull g η x = η (G x) := rfl

theorem pull_symm : (pull g).symm = pull g.symm := rfl

@[simp] theorem pull_one : pull (1 : T ≃ₐ[F] T) = MulEquiv.refl (ContinuousQuasiChar T) := by
  apply MulEquiv.ext
  intro χ
  apply ContinuousMonoidHom.ext
  intro u
  rfl

theorem pull_mul (h : T ≃ₐ[F] T) (χ : ContinuousQuasiChar T) :
    pull (g * h) χ = pull h (pull g χ) := by
  apply ContinuousMonoidHom.ext
  intro u
  rfl

theorem pull_conductor (η : ContinuousQuasiChar T) (n : ℕ)
    (hn : IsMultiplicativeConductor T η n) : IsMultiplicativeConductor T (pull g η) n := by
  refine ⟨fun u hu => hn.trivial _ ((unit_mem_iff g _ u).mpr hu), ?_⟩
  intro r hr
  apply hn.minimal
  intro u hu
  have h := hr _ ((unit_mem_iff g.symm r u).mpr hu)
  rw [pull_apply, show G (Units.map g.symm.toAlgHom.toMonoidHom u) = u from
    Units.ext (g.apply_symm_apply (u:T))] at h
  exact h

/-- Transport retaining the given exact conductor. -/
noncomputable def data (ν : LocalQuasiCharData T) : LocalQuasiCharData T :=
  ⟨pull g ν.character, ν.conductor, pull_conductor g _ _ ν.isConductor⟩

@[simp] theorem data_character (ν : LocalQuasiCharData T) :
    (data g ν).character = pull g ν.character := rfl

@[simp] theorem data_conductor (ν : LocalQuasiCharData T) :
    (data g ν).conductor = ν.conductor := rfl

variable (ψ : LocalAddCharData T) (hψg : ∀ x : T, ψ.character (g x) = ψ.character x)

include hψg

theorem pull_linear (η : ContinuousQuasiChar T) (n : ℕ) (c : T)
    (hl : ∀ u : Tˣ, u ∈ unitFiltration T n → η u = ψ.character (c * ((u:T)-1))) :
    ∀ u : Tˣ, u ∈ unitFiltration T n →
      pull g η u = ψ.character (g.symm c * ((u:T)-1)) := by
  intro u hu
  rw [pull_apply, hl _ ((unit_mem_iff g n u).mpr hu), ← hψg (g.symm c * ((u:T)-1)),
    map_mul g, g.apply_symm_apply, map_sub g, map_one g]
  rfl

theorem twistCoefficient (ν : LocalQuasiCharData T) (c : T)
    (hc : TwistCoefficient T ψ ν c) :
    TwistCoefficient T ψ (data g ν) (g.symm c) := by
  refine ⟨?_, pull_linear g ψ hψg ν.character _ c hc.2⟩
  rcases hc.1 with ⟨hd, rfl⟩ | ⟨hd, ho⟩
  · exact Or.inl ⟨hd, map_zero _⟩
  · exact Or.inr ⟨hd, (ord_galoisConjugate F T g.symm c).trans ho⟩

end Pull

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  [Polynomial.IsSplittingField F T (integralBoundaryOctic s N)]
  (b : ℕ) (hb : 0 < b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (hℓ : ord T ((ϖ:T)^b) = (((ramificationIndex F T * m / 4 : ℕ):ℤ):WithTop ℤ))
  (ψ : LocalAddCharData T) (hψ : ψ.conductor = -1)
  (g : T ≃ₐ[F] T) (hψg : ∀ x : T, ψ.character (g x) = ψ.character x)
  (X : Subgroup (ContinuousQuasiChar T))

local notation "ℓ" => (ϖ:T)^b
local notation "S₀" => scaledS F T m N s hN hs ℓ hℓ
local notation "B₀" => scaledB F T m N s hN hs ℓ hℓ

include hb hϖ hψ hψg in
/-- The inverse Galois action on the leading plane realizes precomposition
on the character side. -/
theorem digit_equivariant
    (e : X ≃* Multiplicative (boundaryRootModule S₀ B₀))
    (he : ∀ η : X, ∃ (c : T) (r : ringOfIntegers T),
      (r:T) = c * (ϖ:T)^b ∧
      (∀ u : Tˣ, u ∈ unitFiltration T (b/2+1) → η.val u = ψ.character (c * ((u:T)-1))) ∧
      residueMap T r = (e η).toAdd.val)
    (η η' : X) (hη : η'.val = pull g η.val) :
    (e η').toAdd = planeAction F T m N s hN hs ℓ hℓ g.symm (e η).toAdd := by
  obtain ⟨c, r, hr, hl, hd⟩ := he η
  let a : ringOfIntegers T := ⟨ℓ / g.symm ℓ, (ord_nonneg_iff_mem_integer T _).mp
    (scale_order F T m ℓ hℓ g.symm).ge⟩
  let r' := galoisIntegerEquiv F T g.symm r * a
  have hr' : (r':T) = g.symm c * ℓ := by
    have hg : g.symm ℓ ≠ 0 :=
      (map_ne_zero_iff g.symm g.symm.injective).mpr (pow_ne_zero b hϖ.ne_zero)
    change g.symm (r:T) * (ℓ / g.symm ℓ) = _
    rw [hr, map_mul]
    field_simp
  have hl' : ∀ u : Tˣ, u ∈ unitFiltration T (b/2+1) →
      η'.val u = ψ.character (g.symm c * ((u:T)-1)) := by
    rw [hη]
    exact pull_linear g ψ hψg η.val _ c hl
  apply Subtype.ext
  rw [← BoundaryTwistDigits.digit_eq T b hb ψ hψ ϖ hϖ X S₀ B₀ e he η' _ r' hr' hl',
    planeAction_apply, ← hd, BoundaryResidueAction.action_residue]
  exact map_mul (residueMap T) _ _

end GL3LLC.BoundaryCharacterAction
