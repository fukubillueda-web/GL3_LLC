import GL3LLC.RelativeTameSection
import GL3LLC.RelativeLaurentUnit

/-!
# Character evaluation in a family with discrete coefficients

Corestriction through the three relative Laurent substitutions makes
each character tame on the target. Evaluate on its parameter and
combine the three lines. All vertical points, including the points
over finite extensions of the constants, use the same character.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.RelativeBasis

open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
open CubicResidueData Geometry LaurentEmbedding

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]

variable (χ : Character (genericPoint (Punctured k[X])) B) (f : LocalCharacters k B)
  (he : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
    χ.val (germ y g) = f K y (recMap K⸨X⸩ g))
  (c : ℕ) (hb : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
    ∀ u ∈ unitFiltration K⸨X⸩ (c+1), f K y u = 1)

include he hb in
theorem parameter_value (N : ℕ) (hN : 0 < N) (hp : ¬ 3 ∣ N) (u : k[X]⟦X⟧) (hu : IsUnit u)
    (hd : c < N) :
    ∃ L : Character (genericPoint k[X]) B,
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        f K y (chart y N hN hp u hu).T = L.value y := by
  let F : LocalCharacters k B := fun K _ _ _ y =>
    let T := chart y N hN hp u hu
    (f K y).comp (Units.map (algebraMap K⸨X⸩ (Extension (T.T : K⸨X⸩) T.positive)).toMonoidHom)
  obtain ⟨L,hL⟩ := tame_section (transfer N hN hp u hu χ) F (by
    intro K _ _ _ y g
    exact transfer_germ y N hN hp u hu χ (f K y) (he K y) g) (by
    intro K _ _ _ y a ha
    exact hb K y _ (unitFiltration_antitone K⸨X⸩ hd
      ((chart y N hN hp u hu).principal_depth a ha)))
  refine ⟨L,?_⟩
  intro K _ _ _ y
  rw [← hL K y]
  symm
  apply congrArg (f K y)
  apply Units.ext
  exact Extension.parameter _ (chart y N hN hp u hu).positive

variable {K : Type} [Field K] [Finite K] [CharP K 3]

omit [Finite k] [CharP k 3] [Finite K] [CharP K 3] in
theorem chart_eq (y : k[X] →+* K) (N : ℕ) (hN : 0 < N) (hp : ¬ 3 ∣ N)
    (u : k[X]⟦X⟧) (hu : IsUnit u) :
    ((chart y N hN hp u hu).T : K⸨X⸩) =
      (parameterUnit K : K⸨X⸩) ^ N * (PowerSeries.map y u : K⸨X⸩) := by
  change (PowerSeries.map y (PowerSeries.X ^ N * u) : K⸨X⸩) = _
  rw [map_mul,map_pow,PowerSeries.map_X,map_mul,map_pow,HahnSeries.ofPowerSeries_X]
  rfl

omit [Finite k] [CharP k 3] [Finite K] [CharP K 3] in
theorem chart_one (y : k[X] →+* K) (N : ℕ) (hN : 0 < N) (hp : ¬ 3 ∣ N) :
    (chart y N hN hp 1 isUnit_one).T = parameterUnit K ^ N := by
  apply Units.ext
  rw [chart_eq, map_one, map_one, mul_one, Units.val_pow_eq_pow_val]


include he hb in
/-- The three-line formula of the character evaluation lemma.
The power on the parameter quotient is the signed order of the
original Laurent unit. -/
theorem evaluate (g : (Punctured k[X])ˣ) :
    ∃ L : Character (genericPoint k[X]) B,
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        f K y (Units.map (specialize y).toMonoidHom g) = L.value y := by
  obtain ⟨j,u,hu,_,hs⟩ := exists_specialized_unit g
  let N := Evaluation.N c
  have hn : 0 < N := Nat.succ_pos _
  have hd : c < N := by unfold N Evaluation.N; omega
  have hp : ¬ 3 ∣ N := by unfold N Evaluation.N; omega
  have hq : ¬ 3 ∣ N+1 := by unfold N Evaluation.N; omega
  obtain ⟨A,hA⟩ := parameter_value χ f he c hb N hn hp u hu hd
  obtain ⟨D,hD⟩ := parameter_value χ f he c hb N hn hp 1 isUnit_one hd
  obtain ⟨C,hC⟩ := parameter_value χ f he c hb (N+1) (Nat.succ_pos _) hq 1 isUnit_one
    (Nat.lt_succ_of_lt hd)
  let L : Character (genericPoint k[X]) B :=
    ⟨(A.val / D.val) * (C.val / D.val) ^ j,
      (A.property.div' D.property).mul ((C.property.div' D.property).zpow j)⟩
  refine ⟨L,?_⟩
  intro K _ _ _ y
  let a := Units.map (specialize y).toMonoidHom g
  have hf : (chart y N hn hp u hu).T = parameterUnit K ^ N * Evaluation.unitPart a := by
    apply Units.ext
    rw [chart_eq,Units.val_mul,Units.val_pow_eq_pow_val,(hs K y).2]
  change f K y a = A.value y / D.value y * (C.value y / D.value y) ^ j
  rw [← hA K y,← hD K y,← hC K y,hf,chart_one,chart_one,pow_succ,map_mul,map_mul,
    mul_div_cancel_left,mul_div_cancel_left,← map_zpow,← map_mul,mul_comm,
    ← show unitOrder K⸨X⸩ a = j from (hs K y).1,← Evaluation.decompose]

/-- All choices in evaluation are detected on finite vertical points. -/
theorem unique (A D : Character (genericPoint k[X]) B)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      A.value y = D.value y) : A = D := by
  refine Subtype.ext (detect 1 one_ne_zero _ _ _ A.property D.property ?_)
  intro K _ _ y _ _ p
  letI : CharP K 3 := CharP.of_ringHom_of_ne_zero (y.comp Polynomial.C) 3 (by decide)
  rw [← Character.value_eq A y p,← Character.value_eq D y p,h K y]

include he hb in
/-- Multiplicativity holds on the fundamental group, with finite
constant extensions acting by the appropriate power on Frobenius. -/
theorem evaluation_hom :
    ∃ ev : (Punctured k[X])ˣ →* (Loop (genericPoint k[X]) →* B),
      (∀ g, Continuous (ev g)) ∧
      ∀ (g : (Punctured k[X])ˣ) (K : Type) [Field K] [Finite K] [CharP K 3]
        (y : k[X] →+* K),
        let v := f K y (Units.map (specialize y).toMonoidHom g)
        v = ev g (Loop.transport (path_exists _ (geometricPoint y)).some (frobenius y)) ∧
        ∀ (E : Type) [Field E] [Finite E] [CharP E 3] (a : K →+* E)
          (d : ℕ), Nat.card E = Nat.card K ^ d →
          f E (a.comp y) (Units.map (specialize (a.comp y)).toMonoidHom g) = v ^ d := by
  choose L hL using evaluate χ f he c hb
  have ho : L 1 = (⟨1,continuous_const⟩ : Character (genericPoint k[X]) B) := by
    apply unique
    intro K _ _ _ y
    rw [← hL 1 K y,map_one,map_one]
    rfl
  have hm (g a) : L (g*a) = (⟨(L g).val * (L a).val,
      (L g).property.mul (L a).property⟩ : Character (genericPoint k[X]) B) := by
    apply unique
    intro K _ _ _ y
    change (L (g*a)).value y = (L g).value y * (L a).value y
    rw [← hL,← hL,← hL,map_mul,map_mul]
  let ev : (Punctured k[X])ˣ →* (Loop (genericPoint k[X]) →* B) :=
    ⟨⟨fun g => (L g).val,congrArg Subtype.val ho⟩,fun g a => congrArg Subtype.val (hm g a)⟩
  refine ⟨ev,fun g => (L g).property,?_⟩
  intro g K _ _ _ y
  refine ⟨hL g K y,?_⟩
  intro E _ _ _ a d hd
  exact (hL g E (a.comp y)).trans (((L g).value_extend y a d hd).trans
    (congrArg (· ^ d) (hL g K y).symm))

end
end GL3LLC.Fourier.RelativeBasis
