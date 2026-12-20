import GL3LLC.FourierDeformation
import GL3LLC.RankThreeAdditive

/-!
# The two comparisons of Frobenius values on the affine line

The determinant is evaluated at a fixed Laurent unit and at its
relative substitution. The twisted local constant is expressed as
the quotient of two determinant evaluations on one side, and as
a constant times a character evaluation and an additive polynomial
on the other. The constant is raised to the residue degree.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open WittPolar LaurentEmbedding LaurentEmbedding.Extension CompactInducedLine
open RankThree GodementJacquet Section17Supercuspidal Section17ClassicalDepth
open CubicResidueData ResidualCharThree

noncomputable section

variable {k K : Type} [Field k] [Finite k] [CharP k 3]
  [Field K] [Finite K] [CharP K 3]

/-- The conductor exponent in rank three for dt/t. -/
theorem weil_factor (U : Weil k⸨X⸩) (s : ℂ) :
    LocalWeil.epsilon k⸨X⸩ U.rep (laurentPsi k) s =
      (LocalWeil.central k⸨X⸩ U.rep (laurentPsi k) : ℂ) *
        EpsilonPower.power k⸨X⸩ (LocalWeil.swan k⸨X⸩ U.rep : ℤ) s := by
  have ht := artin_total k standardPsi0 standard_ne_one U.rep U.sm U.irr
  rw [LocalWeil.inertiaFixed_eq_bot _ _ U.irr (by rw [U.dim];decide),
    finrank_bot,add_zero] at ht
  rw [LocalWeil.epsilon,laurentPsi_conductor,← ht]
  congr 2
  omega

namespace Deformation

variable (D : Deformation k) (ν : ContinuousQuasiChar k⸨X⸩) (y : k[X] →+* K)

def theta : ContinuousQuasiChar K⸨X⸩ :=
  D.xi y * normLine (D.t y) (D.positive y) (baseChange (y.comp Polynomial.C) ν)

def weilValue : ℂˣ :=
  determinantValue (D.fiber y) (baseChange (y.comp Polynomial.C) ν)

def autoValue (X : k[X]⸨X⸩ˣ) (R : k[X]) (u : ℂˣ) : ℂˣ :=
  u ^ LaurentConstants.constDegree (y.comp Polynomial.C) *
    (D.theta ν y (specializeUnit y X))⁻¹ * absoluteTraceAddCharThreeUnits K standardPsi0 (y R)

def S := max D.m (3 * sw ν)

theorem twisted_swan :
    LocalWeil.swan K⸨X⸩ ((D.fiber y).twist (baseChange (y.comp Polynomial.C) ν)).rep = D.S ν := by
  refine (sigma_twist_swan _ _ _ _ (D.sw_inducing y) _).trans ?_
  rw [baseChange_sw]
  rfl

theorem weil_value :
    let μ := baseChange (y.comp Polynomial.C) ν
    let U := D.fiber y
    3 * sw U.det < D.m ∧ 3 * sw (U.det * μ^3) ≤ D.S ν ∧
      QuasiCharTrivialOnUnitFiltration _ (secondLine U μ) 1 ∧
      (D.weilValue ν y : ℂ) = weightFactor K (D.S ν) *
        (LocalWeil.central K⸨X⸩ (U.twist μ).rep (laurentPsi K) : ℂ) := by
  intro μ U
  exact ⟨sigma_det_lt _ _ _ _ (D.sw_inducing y) _ U.det_spec,
    determinant_twist_bound U μ _ (D.twisted_swan ν y),secondLine_tame U μ,
    (determinantValue_eq U μ).trans (by rw [show LocalWeil.swan K⸨X⸩ (U.twist μ).rep =
      D.S ν from D.twisted_swan ν y])⟩

/-- A fixed constant u, a relative unit and a polynomial work for
every finite extension, and for every adapted line in each fiber. -/
theorem auto_value :
    ∃ (X : k[X]⸨X⸩ˣ) (R : k[X]) (u : ℂˣ),
      ∀ (L : Type) [Field L] [Finite L] [CharP L 3] (z : k[X] →+* L),
        sw (D.theta ν z) ≤ max (D.m-1) (3*sw ν) ∧
        ∀ (I : Subgroup (Group3 L⸨X⸩)) (χ : I →* ℂˣ), D.adapted z I χ →
          let μ := baseChange (z.comp Polynomial.C) ν
          let P := twist L⸨X⸩ (rep I χ) μ
          swanConductor L⸨X⸩ P = D.S ν ∧
          (D.autoValue ν z X R u : ℂ) =
            weightFactor L (D.S ν) * (central L⸨X⸩ P (laurentPsi L) : ℂ) := by
  obtain ⟨X,R,A,B,hA,hB,h⟩ := automorphic_family D.a D.m D.e D.l D.c D.ha D.hm
    D.hpos D.hp D.he D.hml D.hl D.Γ D.hr ν
  let u := Units.mk0 (weightFactor k (D.S ν) * residualGauss D.m (sw ν) A B)
    (mul_ne_zero (weightFactor_ne_zero _ _) (residualGauss_ne_zero _ _ _ _ hA hB D.hp))
  refine ⟨X,R,u,?_⟩
  intro L _ _ _ z
  obtain ⟨_,_,hb,hv⟩ := h L z
  refine ⟨hb,?_⟩
  intro I χ ht
  obtain ⟨hs,hv'⟩ := hv I χ ht
  let g := z.comp Polynomial.C
  refine ⟨hs,?_⟩
  have hl : (u : ℂ) ^ LaurentConstants.constDegree g =
      weightFactor L (D.S ν) * residualGauss D.m (sw ν) (g A) (g B) :=
    (gauss_family g _ _ _ _ hA hB D.hp).symm
  rw [autoValue,Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val,hl,hv']
  change _ = weightFactor L (D.S ν) *
    ((D.theta ν z (specializeUnit z X) : ℂ)⁻¹ *
      (absoluteTraceAddCharThreeUnits L standardPsi0 (z R) : ℂ) *
      residualGauss D.m (sw ν) (g A) (g B))
  ring

/-- Equality of the two expressions is automatic on the principal
open. At every point it is equivalent to the full twisted identity. -/
theorem value_comparison :
    ∃ (X : k[X]⸨X⸩ˣ) (R : k[X]) (u : ℂˣ),
      ∀ (L : Type) [Field L] [Finite L] [CharP L 3] (z : k[X] →+* L),
        let μ := baseChange (z.comp Polynomial.C) ν
        let U := (D.fiber z).twist μ
        sw (D.theta ν z) ≤ max (D.m-1) (3*sw ν) ∧
        (z D.locus ≠ 0 → D.weilValue ν z = D.autoValue ν z X R u) ∧
        ∀ (I : Subgroup (Group3 L⸨X⸩)) (χ : I →* ℂˣ), D.adapted z I χ →
          let P := twist L⸨X⸩ (rep I χ) μ
          (D.weilValue ν z = D.autoValue ν z X R u ↔
            ∀ s : ℂ, LocalWeil.epsilon L⸨X⸩ U.rep (laurentPsi L) s =
              epsilon L⸨X⸩ P (laurentPsi L) s) := by
  obtain ⟨X,R,u,h⟩ := D.auto_value ν
  refine ⟨X,R,u,?_⟩
  intro L _ _ _ z μ U
  obtain ⟨hb,hv⟩ := h L z
  have hw := (D.weil_value ν z).2.2.2
  have ha : LocalWeil.swan L⸨X⸩ U.rep = D.S ν := D.twisted_swan ν z
  have he (I : Subgroup (Group3 L⸨X⸩)) (χ : I →* ℂˣ) (ht : D.adapted z I χ) :
      D.weilValue ν z = D.autoValue ν z X R u ↔
        LocalWeil.central L⸨X⸩ U.rep (laurentPsi L) =
          central L⸨X⸩ (twist L⸨X⸩ (rep I χ) μ) (laurentPsi L) := by
    rw [← Units.val_inj,hw,(hv I χ ht).2,mul_right_inj' (weightFactor_ne_zero _ _)]
    exact Units.val_inj
  refine ⟨hb,?_,?_⟩
  · intro hz
    obtain ⟨I,χ,ht,_⟩ := (D.exists_adapted z).2
    obtain ⟨hs,hmatch⟩ := (D.match_on_open z hz).2 I χ ht
    exact (he I χ ht).mpr (central_of_match _ (laurentPsi_conductor L)
      (model I χ hs) (D.fiber z) hmatch μ)
  intro I χ ht P
  have hP : swanConductor L⸨X⸩ P = D.S ν := (hv I χ ht).1
  rw [he I χ ht]
  constructor
  · intro h' s
    rw [weil_factor,ha,epsilon,hP,h']
  intro he'
  have hh := he' (1/2)
  rw [LocalWeil.epsilon_half,epsilon,EpsilonPower.power_half,mul_one] at hh
  exact Units.ext hh

/-- Substitute the entire relative parameter into any base element,
with no separability condition at the special point. -/
theorem relative_unit (g : k⸨X⸩ˣ) :
    ∃ G : k[X]⸨X⸩ˣ, (G : k[X]⸨X⸩).order = 3 * (g : k⸨X⸩).order ∧
      ∀ (L : Type) [Field L] [Finite L] [CharP L 3] (z : k[X] →+* L),
        D.xi z (specializeUnit z G) =
          D.line z (Units.map (WittLift.map (z.comp Polynomial.C)).toMonoidHom g) := by
  obtain ⟨G,hG,ho,h⟩ := exists_substitution D.T D.T_order D.T_leading g g.ne_zero
  refine ⟨hG.unit,ho,?_⟩
  intro L _ _ _ z
  have hu : specializeUnit z hG.unit =
      Units.map (embed (D.t z) (D.positive z)).toMonoidHom
        (Units.map (WittLift.map (z.comp Polynomial.C)).toMonoidHom g) :=
    Units.ext (h L z (D.positive z))
  rw [hu]
  rfl

def constantSeries (g : k⸨X⸩ˣ) : k[X]⸨X⸩ˣ :=
  Units.map (WittLift.map (Polynomial.C : k →+* k[X])).toMonoidHom g

omit [Finite k] [CharP k 3] [Finite K] [CharP K 3] in
theorem constantSeries_spec (g : k⸨X⸩ˣ) :
    specializeUnit y (constantSeries g) =
      Units.map (WittLift.map (y.comp Polynomial.C)).toMonoidHom g := by
  apply Units.ext
  ext i
  rfl

omit [Finite k] [CharP k 3] in
theorem constantSeries_zero (g : k⸨X⸩ˣ) :
    specializeUnit (origin k) (constantSeries g) = g := by
  apply Units.ext
  ext i
  exact Polynomial.eval_C

/-- Pointwise testing for the scalar line, including recovery at zero. -/
theorem determinant_comparison (g : k⸨X⸩ˣ) :
    ∃ G : k[X]⸨X⸩ˣ,
      (∀ (L : Type) [Field L] [Finite L] [CharP L 3] (z : k[X] →+* L),
        z D.locus ≠ 0 →
        (D.fiber z).det (specializeUnit z (constantSeries g)) =
          D.xi z (specializeUnit z G)) ∧
      D.xi (origin k) (specializeUnit (origin k) G) = D.line (origin k) g := by
  obtain ⟨G,_,h⟩ := D.relative_unit g
  refine ⟨G,?_,?_⟩
  · intro L _ _ _ z hz
    rw [h L z,(D.match_on_open z hz).1,constantSeries_spec]
  rw [h k (origin k),← constantSeries_spec,constantSeries_zero]

end Deformation
end
end GL3LLC.Fourier
