import GL3LLC.AffineReducedLine
import GL3LLC.RelativeCharacterEvaluation

/-!
# Adic evaluation on a punctured relative disk

Evaluate simultaneously at every precision. Frobenius density puts
the image of the resulting line in the original compact image, so
the lift uses the same coefficient field as the input. An arbitrary
constant Weil scalar contributes its signed power.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.RelativeBasis

open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
open CubicResidueData Geometry LaurentEmbedding

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

open LaurentConstants

variable (ι : ℂ ≃+* PadicAlgCl 2)

abbrev atPoint {K : Type} [Field K] [Finite K] (y : k[X] →+* K) :=
  Loop.transport (path_exists (genericPoint k[X]) (geometricPoint y)).some (frobenius y)

variable (χ : Loop (genericPoint (Punctured k[X])) →* ℂˣ)
  (hc : Continuous fun g => ι (χ g : ℂ))
  (f : Fourier.Family k)
  (c : ℕ) (hb : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
    sw (f K y) ≤ c)
  (g : (Punctured k[X])ˣ)

include hc hb in
theorem evaluate_adic
    (he : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (w : W K⸨X⸩),
      χ (germ y w) = f K y (recMap K⸨X⸩ w)) :
    ∃ φ : Loop (genericPoint k[X]) →* ℂˣ,
      Continuous (fun a => ι (φ a : ℂ)) ∧ Set.range φ ⊆ Set.range χ ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        f K y (Units.map (specialize y).toMonoidHom g) = φ (atPoint y) := by
  let V : Values k ℂˣ := fun K _ _ _ y => f K y (Units.map (specialize y).toMonoidHom g)
  apply affine_reduced_line ι χ hc V
  · intro K _ _ _ y
    obtain ⟨w,hw⟩ := (reciprocity K⸨X⸩).1 (Units.map (specialize y).toMonoidHom g)
    refine ⟨germ y w,?_⟩
    rw [he K y w,hw]
  · intro n
    let L : Character (genericPoint (Punctured k[X])) (ModGroup ι n) :=
      ⟨(reduce ι n).comp χ,continuous_reduce ι n χ hc⟩
    let F : LocalCharacters k (ModGroup ι n) :=
      fun K _ _ _ y => (reduce ι n).comp (f K y).toMonoidHom
    refine evaluate L F ?_ c ?_ g
    · intro K _ _ _ y w
      exact congrArg (reduce ι n) (he K y w)
    · intro K _ _ _ y u hu
      have hs := hb K y
      have ht := ((canonicalLocalQuasiCharData K⸨X⸩ (f K y)).trivialOnUnitFiltration_iff
        (c+1)).mpr (by unfold sw at hs; omega)
      change reduce ι n (f K y u) = 1
      rw [show f K y u = 1 from ht u hu,map_one]

omit [Finite k] [CharP k 3] in
/-- The coefficient reductions of the lift satisfy constant extension
compatibility, and jointly detect the same identity in characteristic zero. -/
theorem adic_extend (φ : Loop (genericPoint k[X]) →* ℂˣ)
    (hφ : Continuous fun a => ι (φ a : ℂ))
    {K E : Type} [Field K] [Finite K] [Field E] [Finite E]
    (y : k[X] →+* K) (a : K →+* E) (d : ℕ) (hd : Nat.card E = Nat.card K ^ d) :
    φ (atPoint (a.comp y)) = φ (atPoint y) ^ d := by
  apply reduce_ext ι
  intro n
  rw [map_pow]
  let L : Character (genericPoint k[X]) (ModGroup ι n) :=
    ⟨(reduce ι n).comp φ,continuous_reduce ι n φ hφ⟩
  exact L.value_extend y a d hd

theorem adic_unique (φ ψ : Loop (genericPoint k[X]) →* ℂˣ)
    (hφ : Continuous fun a => ι (φ a : ℂ)) (hψ : Continuous fun a => ι (ψ a : ℂ))
    (he : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      φ (atPoint y) = ψ (atPoint y)) : φ = ψ := by
  ext a : 1
  apply reduce_ext ι
  intro n
  let L : Character (genericPoint k[X]) (ModGroup ι n) :=
    ⟨(reduce ι n).comp φ,continuous_reduce ι n φ hφ⟩
  let M : Character (genericPoint k[X]) (ModGroup ι n) :=
    ⟨(reduce ι n).comp ψ,continuous_reduce ι n ψ hψ⟩
  have h : L = M := unique L M fun K _ _ _ y => congrArg (reduce ι n) (he K y)
  exact congrArg (fun e => e.val a) h

include hc hb in
/-- Evaluation for an arbitrary constant Weil scalar. The output
retains the continuous image bound and a single Frobenius scalar.
The signed order is the same at all finite points. -/
theorem evaluate_weil (α : ℂˣ)
    (he : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (w : W K⸨X⸩),
      (α ^ constDegree (y.comp Polynomial.C)) ^ unitOrder K⸨X⸩ (recMap K⸨X⸩ w) *
        χ (germ y w) = f K y (recMap K⸨X⸩ w)) :
    ∃ (j : ℤ) (φ : Loop (genericPoint k[X]) →* ℂˣ),
      Continuous (fun a => ι (φ a : ℂ)) ∧ Set.range φ ⊆ Set.range χ ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        unitOrder K⸨X⸩ (Units.map (specialize y).toMonoidHom g) = j ∧
        f K y (Units.map (specialize y).toMonoidHom g) =
          (α ^ j) ^ constDegree (y.comp Polynomial.C) * φ (atPoint y) := by
  obtain ⟨j,_,_,_,hj⟩ := exists_specialized_unit g
  have aux (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :=
    exists_unramified_value K⸨X⸩ (parameterUnit K) (parameterUnit_ord K)
      (α ^ constDegree (y.comp Polynomial.C))
  choose μ hμ hv using aux
  have val (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (a : K⸨X⸩ˣ) :
      μ K y a = (α ^ constDegree (y.comp Polynomial.C)) ^ unitOrder K⸨X⸩ a := by
    have hu := hμ K y _ ((mem_unitGroup_iff_ord_eq_zero _ _).mpr (Evaluation.unitPart_ord a))
    have h := congrArg (μ K y) (Evaluation.decompose a)
    rw [map_mul,map_zpow,hu,mul_one,hv] at h
    exact h
  let F : Fourier.Family k := fun K _ _ _ y => f K y / μ K y
  have hF (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :
      sw (F K y) ≤ c := by
    have ht : QuasiCharTrivialOnUnitFiltration K⸨X⸩ (f K y) (c+1) :=
      ((canonicalLocalQuasiCharData K⸨X⸩ (f K y)).trivialOnUnitFiltration_iff (c+1)).mpr
        (by have h := hb K y; unfold sw at h; omega)
    have hm : QuasiCharTrivialOnUnitFiltration K⸨X⸩ (F K y) (c+1) := by
      intro u hu
      change f K y u / μ K y u = 1
      rw [ht u hu,hμ K y _ (unitFiltration_le_unitGroup _ _ hu),div_one]
    have hd := ((canonicalLocalQuasiCharData K⸨X⸩ (F K y)).trivialOnUnitFiltration_iff
      (c+1)).mp hm
    unfold sw
    omega
  obtain ⟨φ,hφ,hr,heq⟩ := evaluate_adic ι χ hc F c hF g (by
    intro K _ _ _ y w
    change χ _ = f K y _ / μ K y _
    rw [← he K y w,val,mul_div_cancel_left])
  refine ⟨j,φ,hφ,hr,?_⟩
  intro K _ _ _ y
  refine ⟨(hj K y).1,?_⟩
  rw [← heq K y]
  let a := Units.map (specialize y).toMonoidHom g
  change f K y a = (α ^ j) ^ constDegree (y.comp Polynomial.C) * (f K y a / μ K y a)
  rw [val,show unitOrder K⸨X⸩ a = j from (hj K y).1,← zpow_natCast,← zpow_natCast,
    ← zpow_mul,← zpow_mul,mul_comm j,mul_div_cancel]

include hc hb in
theorem evaluate_reduction (α : ℂˣ)
    (he : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (w : W K⸨X⸩),
      (α ^ constDegree (y.comp Polynomial.C)) ^ unitOrder K⸨X⸩ (recMap K⸨X⸩ w) *
        χ (germ y w) = f K y (recMap K⸨X⸩ w)) (n : ℕ) :
    WeilLine (k := k) (fun K _ _ _ y =>
      reduce ι n (f K y (Units.map (specialize y).toMonoidHom g))) := by
  obtain ⟨j,φ,hφ,_,h⟩ := evaluate_weil ι χ hc f c hb g α he
  refine ⟨reduce ι n (α ^ j),⟨(reduce ι n).comp φ,continuous_reduce ι n φ hφ⟩,?_⟩
  intro K _ _ _ y
  dsimp only
  rw [(h K y).2,map_mul,map_pow]
  rfl

omit [Finite k] [CharP k 3] in
include hb in
/-- Changing the unit part above the common conductor leaves the
evaluation on every finite point unchanged. -/
theorem value_jet (g' : (Punctured k[X])ˣ) {K : Type} [Field K] [Finite K] [CharP K 3]
    (y : k[X] →+* K)
    (he : Units.map (specialize y).toMonoidHom (g / g') ∈ unitFiltration K⸨X⸩ (c+1)) :
    f K y (Units.map (specialize y).toMonoidHom g) =
      f K y (Units.map (specialize y).toMonoidHom g') := by
  have ht : QuasiCharTrivialOnUnitFiltration K⸨X⸩ (f K y) (c+1) :=
    ((canonicalLocalQuasiCharData K⸨X⸩ (f K y)).trivialOnUnitFiltration_iff (c+1)).mpr
      (by have h := hb K y; unfold sw at h; omega)
  have hh := ht _ he
  rw [map_div,map_div,div_eq_one] at hh
  exact hh

end
end GL3LLC.Fourier.RelativeBasis
