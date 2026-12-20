import GL3LLC.BoundaryCharacterAction
import GL3LLC.MixedDepressed

/-!
# Galois invariance of the automorphic twist factors

The norm and trace of every scalar translate of a depressed parameter
are compatible with the automorphism. The two automorphic formulas then
give the same values on conjugate twists. In the high range this uses
the corresponding invariance of the rank-one epsilon factors.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryAutomorphicInvariant

open AutomorphicCubic GodementJacquet BoundaryCharacterAction IwahoriDeterminantPhase
open CubicResidueData CubicTwistResidue

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  [CharP (ResidueField T) 3] {m : ℕ}
  (B : CubicParameter T m) (hp : ¬ 3 ∣ m)
  (φ : LocalAddCharData T) (hφ : φ.conductor = -1)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 T) V) (ξ : ContinuousQuasiChar B.E)
  (hmodel : B.Model φ ρ ξ)
  (N s₀ : T) (hA : B.Depressed N s₀)
  (g : T ≃ₐ[F] T) (hgN : g N = N) (hgs : g s₀ = s₀)
  (hφg : ∀ x : T, φ.character (g x) = φ.character x)
  (hξ : ∀ x y : B.Eˣ, ∀ c : T, (x:B.E) = B.β + algebraMap T B.E c →
    (y:B.E) = B.β + algebraMap T B.E (g.symm c) → ξ y = ξ x)
  (hline : ∀ ν : LocalQuasiCharData T, ∀ (Γν : AdmissibleGamma T ν φ)
    (Γμ : AdmissibleGamma T (data g ν) φ) (z : ℂ),
    LocalWeil.lineEpsilon T (data g ν) φ Γμ z = LocalWeil.lineEpsilon T ν φ Γν z)

local notation "G" => Units.map g.toAlgHom.toMonoidHom

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeExtension F T] [Module.Finite F T] [CharP (ResidueField T) 3] in
include hp hA hgN hgs in
theorem norm_shift (x y : B.Eˣ) (c : T) (hx : (x:B.E) = B.β + algebraMap T B.E c)
    (hy : (y:B.E) = B.β + algebraMap T B.E (g.symm c)) :
    G (normUnits T B.E y) = normUnits T B.E x := by
  apply Units.ext
  change g (Algebra.norm T (y:B.E)) = Algebra.norm T (x:B.E)
  rw [hy, hx, B.depressed_norm hp N s₀ hA, B.depressed_norm hp N s₀ hA,
    map_add, map_add, map_mul, map_pow, hgN, hgs, g.apply_symm_apply]

include hp hφ hmodel in
private theorem factors (ν : LocalQuasiCharData T) (c : T) (hc : TwistCoefficient T φ ν c) :
    ∃ x : B.Eˣ, (x:B.E) = B.β + algebraMap T B.E c ∧
      CubicWeil.FormulasAt T B.E m φ hφ ξ B.β
        ((commonResidue T B.E B.degree B.res).symm
          (residueMap B.E (leadingUnit B.E B.pi B.uniformizer m B.β B.order)))
        ν c x (epsilon T (twist T ρ ν.character) φ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  have hchar : residueCharacteristic T = 3 := ringChar.eq _ 3
  have hn : B.β + algebraMap T B.E c ≠ 0 := by
    apply (ord_ne_top_iff B.E).mp
    rw [shift_order T B.E B.degree B.res m hp B.β B.order φ ν c hc]
    exact WithTop.coe_ne_top
  obtain ⟨_, I, χ, ha, hi⟩ := hmodel
  have hρ := adapted_supercuspidal T B.E B.degree B.res B.pi B.uniformizer m hm hp
    φ hφ hchar B.β B.order ξ I χ ha ρ hi
  let x := Units.mk0 _ hn
  exact ⟨x, rfl, (automorphic_factors T B.E B.degree B.res B.pi B.uniformizer φ hφ
    m hm B.β B.order ξ I χ ha ρ hi hρ ν c hc x rfl hchar hp).2⟩

include hp hφ hmodel hA hgN hgs hφg hξ hline

/-- Comparison of the two ranges using the same choice of linearizer
transported by the inverse automorphism. -/
theorem epsilon_data (ν : LocalQuasiCharData T) (z : ℂ) :
    epsilon T (twist T ρ (data g ν).character) φ z =
      epsilon T (twist T ρ ν.character) φ z := by
  have hchar : residueCharacteristic T = 3 := ringChar.eq _ 3
  obtain ⟨c, hc⟩ := exists_twistCoefficient T hchar φ hφ ν
  obtain ⟨x, hx, hxlow, hxhigh⟩ := factors T B hp φ hφ ρ ξ hmodel ν c hc
  obtain ⟨y, hy, hylow, hyhigh⟩ := factors T B hp φ hφ ρ ξ hmodel
    (data g ν) (g.symm c) (twistCoefficient g φ hφg ν c hc)
  have hn := norm_shift F T B hp N s₀ hA g hgN hgs x y c hx hy
  have hxy := hξ x y c hx hy
  have hne : m ≠ 3 * (ν.conductor - 1) := fun h => hp ⟨_,h⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨u, hu, hxu⟩ := hxhigh h
    obtain ⟨v, hv, hyv⟩ := hyhigh h
    have hgu : G v = u := by
      apply Units.ext
      change g (v:T) = (u:T)
      rw [hv, hu, g.apply_symm_apply]
    have hval : (data g ν).character (normUnits T B.E y / v^3) =
        ν.character (normUnits T B.E x / u^3) := by
      rw [data_character, pull_apply, map_div, map_pow, hn, hgu]
    obtain ⟨Γν⟩ : Nonempty (AdmissibleGamma T ν φ) := AdmissibleGamma.exists_admissible
    obtain ⟨Γμ⟩ : Nonempty (AdmissibleGamma T (data g ν) φ) := AdmissibleGamma.exists_admissible
    rw [hyv Γμ z, hxu Γν z, hxy, hval, hline ν Γν Γμ z]
  · have hval : (data g ν).character (normUnits T B.E y) = ν.character (normUnits T B.E x) := by
      rw [data_character, pull_apply, hn]
    have hphase : φ.character (3 * g.symm c) = φ.character (3 * c) := by
      rw [← hφg (3 * g.symm c), map_mul g, map_ofNat, g.apply_symm_apply]
    rw [hylow h z, hxlow h z, hxy, hval, B.depressed_trace hp N s₀ hA, zero_add, zero_add, hphase]

/-- Invariance of the actual character-twisted epsilon factors. -/
theorem epsilon_pull (ν : ContinuousQuasiChar T) (z : ℂ) :
    epsilon T (twist T ρ (pull g ν)) φ z = epsilon T (twist T ρ ν) φ z :=
  epsilon_data F T B hp φ hφ ρ ξ hmodel N s₀ hA g hgN hgs hφg hξ hline
    (canonicalLocalQuasiCharData T ν) z

end GL3LLC.BoundaryAutomorphicInvariant
