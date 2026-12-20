import GL3LLC.BoundaryConstruction
import GL3LLC.BoundaryCharacterExtension
import GL3LLC.BoundaryCubeResidueCompatibility
import GL3LLC.BoundaryTameDescent
import GL3LLC.TameNormCoefficient
import Mathlib.Tactic

open LanglandsFirstMainLemma

noncomputable section

namespace GL3LLC.BoundaryRepresentationAssembly

open GL3LLC.BoundaryConstruction
open GL3LLC.BoundaryCharacterExtension
open GL3LLC.BoundaryCubeResidueCompatibility
open GL3LLC.BoundaryTameDescent
open GL3LLC.TameNormCoefficient

/-!
This file is the manuscript-facing assembly layer for the mixed boundary case.
The preceding files prove the residue, correction, cube, extension, and tame
norm algebra.  The genuinely representation-theoretic statements are exposed
below as small certificates for the results cited in the manuscript.  None of
the certificates contains the boundary theorem or its final matching claim.
-/

section Interfaces

/-! ### BH parameter change and the adapted/root-lift input -/

structure AdaptedRootLiftInput
    (F L k SimpleCharacter : Type*) [CommGroup F] [CommGroup L] [Field k] where
  ι : F →* L
  beta : L
  gamma : L
  A : F
  s₁ : F
  u : L
  root : k
  cResidue : k
  dResidue : k
  root_equation : root ^ (4 : Nat) - cResidue * root ^ (3 : Nat) +
    dResidue ^ (2 : Nat) = 0
  gamma_cube_equation : gamma ^ 3 = ι A * u
  theta : SimpleCharacter
  liftedTheta : SimpleCharacter
  same_simple_character : liftedTheta = theta

/-! ### BK compact induction, cubic induction, and local class field theory -/

structure CubicInductionFormulas
    (F L Rep : Type*) [CommGroup F] [CommGroup L]
    (h : ℕ) (chi : L →* ℂˣ) where
  ι : F →* L
  omega : F →* ℂˣ
  induced : (L →* ℂˣ) → Rep
  delta : Rep → Rep
  irreducible : Rep → Prop
  imprimitive : Rep → Prop
  swan : Rep → ℕ
  determinant : Rep → F →* ℂˣ
  irreducible_formula : irreducible (delta (induced chi))
  imprimitive_formula : imprimitive (delta (induced chi))
  swan_formula : swan (delta (induced chi)) = 2 * h
  determinant_formula : determinant (delta (induced chi)) = chi.comp ι

/-! ### Tame splitting/norm pullback and the self-twist/local-converse input -/

structure TameSplittingInput (Rep RepT : Type*) where
  pullback : TameNormPullbackData
  base_change : Rep → RepT
  norm_pullback : Rep → RepT
  norm_pullback_is_base_change : ∀ r, norm_pullback r = base_change r
  tame_splitting : Prop

structure SelfTwistConverseInput (Rep Char H : Type*)
    [CommGroup Char] [Group H] where
  self_twists : FiniteSelfTwistData Rep Char
  frame : GaloisFrameComparison Rep Char H self_twists
  local_converse : Prop

/-! ### Explicit local-factor interface used for the all-twists conclusion -/

structure BoundaryFactorInput
    (L RepA RepW Nu S : Type*) [CommGroup L] where
  automorphic_factor : RepA → Nu → S → ℂ
  weil_factor : RepW → Nu → S → ℂ
  explicit_factor : (L →* ℂˣ) → Nu → S → ℂ
  automorphic_formula :
    ∀ (pi : RepA) (chi : L →* ℂˣ) (nu : Nu) (s : S),
      automorphic_factor pi nu s = explicit_factor chi nu s
  induction_formula :
    ∀ (sigma : RepW) (chi : L →* ℂˣ) (nu : Nu) (s : S),
      weil_factor sigma nu s = explicit_factor chi nu s
  correction_transport :
    ∀ (xi chi : L →* ℂˣ) (nu : Nu) (s : S),
      explicit_factor xi nu s = explicit_factor chi nu s

end Interfaces

section AlgebraicAssembly

/-! The first theorem assembles the exact numerical boundary hypotheses. -/

theorem boundary_hypotheses_are_consistent
    {e h m : ℕ} (hm : m = 2 * h) (hh : h < 3 * e)
    (hprime : ¬ 3 ∣ m) :
    m < 6 * e ∧ ¬ 3 ∣ h ∧ 3 * h - m = h := by
  refine ⟨?_, ?_, ?_⟩
  · exact boundary_even_conductor_bound hm hh
  · apply GL3LLC.half_conductor_prime_to_three
    simpa [hm] using hprime
  · omega

/-! The field correction and quartic root are kept separate from the
representation certificates.  This is the new algebraic core used below. -/

theorem boundary_root_and_correction_phase
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ)
    (hFrob : ∀ z : k, Psi (z ^ 3) = Psi z)
    {C D y : k} (hC : C ≠ 0) (hD : D ≠ 0)
    (hy : y ^ 4 - C * y ^ 3 + D ^ 2 = 0) :
    y ≠ 0 ∧
      Psi (-(C ^ 2 / D)) = Psi (-(y ^ 2 / D)) := by
  have hy0 : y ≠ 0 := by
    intro hy0
    subst y
    exact hD (by simpa using hy)
  exact ⟨hy0, quartic_root_residue_phase Psi hFrob hC hD hy⟩

/-! This is the character step of the manuscript.  The cube identity is
derived from the base restriction and the quartic phase, then the unique
character on the cubic quotient is constructed by `existsUnique...`. -/

theorem assemble_boundary_character
    {F L k : Type*} [CommGroup F] [CommGroup L] [Field k] [CharP k 3]
    (D : CubicDecomposition L) (ι : F →* L) (omega : F →* ℂˣ)
    (phi : D.H →* ℂˣ) (xi : L →* ℂˣ) (Psi : AddChar k ℂˣ)
    (hFrob : ∀ z : k, Psi (z ^ 3) = Psi z)
    {C D₀ y : k} (hC : C ≠ 0) (hD₀ : D₀ ≠ 0)
    (hy : y ^ 4 - C * y ^ 3 + D₀ ^ 2 = 0)
    (a : F) (beta : L) (u : L)
    (hι : ∀ f : F, ι f ∈ D.H) (hu : u ∈ D.H)
    (hbase : xi.comp ι = omega)
    (hphi_base : ∀ f : F, phi ⟨ι f, hι f⟩ = omega f)
    (hphi_u : phi ⟨u, hu⟩ = Psi (-(y ^ 2 / D₀)))
    (hxi_unit : xi (beta ^ 3 / ι a) = Psi (-(C ^ 2 / D₀)))
    (hfactor : D.gamma ^ 3 = ι a * u) :
    ∃! chi : L →* ℂˣ,
      (∀ z : D.H, chi (z : L) = phi z) ∧
        chi.comp ι = omega ∧ chi D.gamma = xi beta := by
  have hcube_xi : xi beta ^ 3 = omega a * phi ⟨u, hu⟩ := by
    have hcube := initial_boundary_cube_compatibility
      xi ι omega Psi hFrob hC hD₀ hy beta a
        (Psi (-(y ^ 2 / D₀))) hbase hxi_unit rfl
    calc
      xi beta ^ 3 = omega a * Psi (-(y ^ 2 / D₀)) := hcube
      _ = omega a * phi ⟨u, hu⟩ := by rw [hphi_u]
  have hcompat : (xi beta) ^ 3 = omega a * phi ⟨u, hu⟩ := hcube_xi
  obtain ⟨chi, hchi, huniq⟩ := existsUnique_boundary_character
    D ι omega phi hι hphi_base a u hu
    (by exact hfactor) (xi beta) hcompat
  refine ⟨chi, ?_, ?_⟩
  · exact hchi
  · intro chi' hchi'
    exact huniq chi' hchi'

/-! A compact-induction certificate now turns the character construction into
the representation asserted by the manuscript.  The conductor is stated in
the exact boundary normalization `m = 2h`; the certificate itself supplies
the cited irreducibility, imprimitive, and determinant formulas.  The factor
equalities are not a hypothesis: they are derived from the two explicit
local-factor formulas and the correction transport equation. -/

theorem assemble_boundary_representation
    {F L k RepA RepW Nu S : Type*} [CommGroup F] [CommGroup L]
    [Field k] [CharP k 3]
    (D : CubicDecomposition L) (ι : F →* L) (omega : F →* ℂˣ)
    (phi : D.H →* ℂˣ) (xi : L →* ℂˣ) (Psi : AddChar k ℂˣ)
    (hFrob : ∀ z : k, Psi (z ^ 3) = Psi z)
    {C D₀ y : k} (hC : C ≠ 0) (hD₀ : D₀ ≠ 0)
    (hy : y ^ 4 - C * y ^ 3 + D₀ ^ 2 = 0)
    (a : F) (beta : L) (u : L)
    (hι : ∀ f : F, ι f ∈ D.H) (hu : u ∈ D.H)
    (hbase : xi.comp ι = omega)
    (hphi_base : ∀ f : F, phi ⟨ι f, hι f⟩ = omega f)
    (hphi_u : phi ⟨u, hu⟩ = Psi (-(y ^ 2 / D₀)))
    (hxi_unit : xi (beta ^ 3 / ι a) = Psi (-(C ^ 2 / D₀)))
    (hfactor : D.gamma ^ 3 = ι a * u)
    (e m h : ℕ) (hm : m = 2 * h) (hprime : ¬ 3 ∣ m) (hh : h < 3 * e)
    (R : ∀ chi : L →* ℂˣ,
      CubicInductionFormulas F L RepW h chi)
    (hRι : ∀ chi, (R chi).ι = ι)
    (factor : BoundaryFactorInput L RepA RepW Nu S)
    (pi : RepA) :
    ∃ chi : L →* ℂˣ, ∃ sigma : RepW,
      (R chi).irreducible sigma ∧ (R chi).imprimitive sigma ∧
      (R chi).swan sigma = m ∧ (R chi).determinant sigma = omega ∧
      (∀ nu : Nu, ∀ s : S,
        factor.automorphic_factor pi nu s = factor.weil_factor sigma nu s) := by
  have hboundary : m < 6 * e := boundary_even_conductor_bound hm hh
  have hhalf : ¬ 3 ∣ h := by
    apply GL3LLC.half_conductor_prime_to_three
    simpa [hm] using hprime
  have hphase := boundary_root_and_correction_phase Psi hFrob hC hD₀ hy
  let extResult := assemble_boundary_character D ι omega phi xi Psi hFrob
    hC hD₀ hy a beta u hι hu hbase hphi_base hphi_u hxi_unit hfactor
  let chi : L →* ℂˣ := Classical.choose (ExistsUnique.exists extResult)
  have hchi :
      (∀ z : D.H, chi (z : L) = phi z) ∧
        chi.comp ι = omega ∧ chi D.gamma = xi beta :=
    Classical.choose_spec (ExistsUnique.exists extResult)
  let RI := R chi
  let sigma : RepW := RI.delta (RI.induced chi)
  have hirr : RI.irreducible sigma := by
    simpa [sigma, RI] using RI.irreducible_formula
  have himp : RI.imprimitive sigma := by
    simpa [sigma, RI] using RI.imprimitive_formula
  have hsw : RI.swan sigma = m := by
    rw [show RI.swan sigma = 2 * h by simpa [sigma] using RI.swan_formula]
    omega
  have hdet : RI.determinant sigma = omega := by
    have hdet' : RI.determinant sigma = chi.comp RI.ι := by
      simpa [sigma] using RI.determinant_formula
    rw [hdet', hRι chi, hchi.2.1]
  refine ⟨chi, sigma, hirr, himp, hsw, hdet, ?_⟩
  intro nu s
  calc
    factor.automorphic_factor pi nu s = factor.explicit_factor xi nu s :=
      factor.automorphic_formula pi xi nu s
    _ = factor.explicit_factor chi nu s :=
      factor.correction_transport xi chi nu s
    _ = factor.weil_factor sigma nu s :=
      (factor.induction_formula sigma chi nu s).symm

end AlgebraicAssembly

section TameAssembly

/-! The tame branch is not silently folded into the direct cubic theorem.  This
small theorem records exactly what the norm-coefficient file contributes to
the tame splitting/descent interface. -/

theorem assemble_tame_norm_and_descent
    (N K M : Type*) (degree e : ℕ)
    (coefficient : ℕ → K → N) (valK : K → ℕ) (valN : N → ℕ)
    (hbound : ∀ (i : ℕ) (x : K) (j : ℕ), i ≤ degree → j ≤ valK x →
      (i * j + e - 1) / e ≤ valN (coefficient i x))
    (he : 0 < e) (m b mT : ℕ)
    (hscale : mT = e * m) (hboundary : mT = 4 * b) :
    (boundaryNormCoefficientData_of_bound degree e he coefficient valK valN hbound).ramificationIndex = e ∧
      (tameNormPullbackData e m b mT he hscale hboundary).e * m = mT ∧
      (tameNormPullbackData e m b mT he hscale hboundary).m = m := by
  refine ⟨rfl, ?_, rfl⟩
  exact (tameNormPullbackData e m b mT he hscale hboundary).conductor_scale.symm

end TameAssembly

end GL3LLC.BoundaryRepresentationAssembly

end
