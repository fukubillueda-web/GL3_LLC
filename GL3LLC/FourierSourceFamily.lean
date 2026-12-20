import GL3LLC.FourierRelativeCycles
import GL3LLC.FourierConstantGerm
import GL3LLC.FourierTorusWitt

/-!
# The global source on the relative torus

Use Gabber–Katz for finite characters on a single curve. Restore the
unramified part, spread out by the constant section, then tensor with
the polynomial Witt line. The two germs of the monomial direct image
are identified in Laurent coordinates.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

open CubicResidueData Classical LaurentEmbedding.Extension

variable [Finite k] [CharP k 3] [CharP K 3]

def other : Source → Source
  | .zero => .infinity
  | .infinity => .zero

def constantFamily (χ : ContinuousQuasiChar k⸨X⸩) : Fourier.Family k :=
  fun _ _ _ _ y => baseChange (y.comp Polynomial.C) χ

namespace Classical

/-- Gabber–Katz as recalled by Laumon 2.2.2.2. Only finite lines
and their restrictions at the two rational punctures are used.
Take the product with A¹ and test at its origin. -/
axiom katz {k : Type} [Field k] [Finite k] [CharP k 3] (o : Source) (χ : ContinuousQuasiChar k⸨X⸩) (hf : Set.Finite (Set.range χ)) :
    ∃ (L : Line k) (τ : ContinuousQuasiChar k⸨X⸩),
      QuasiCharTrivialOnUnitFiltration k⸨X⸩ τ 1 ∧
      (∀ g, L.value o (Deformation.origin k) g = χ (recMap _ g)) ∧
      ∀ g, L.value (other o) (Deformation.origin k) g = τ (recMap _ g)

/-- Direct image of a line along b = c X^r. Finite étale direct
image is lisse, and its restriction to each Laurent field is
induction from the corresponding finite extension. At infinity
the parameters on both curves are the reciprocal coordinates.
Stacks 03PK, 03QP, 0959, 03QT. -/
axiom finite_image {k : Type} [Field k] [Finite k] [CharP k 3]
    (r : ℕ) (hr : 0 < r) (hp : ¬3 ∣ r) (c : kˣ) (L : Line k)
    (f g : Fourier.Family k) (h₀ : L.realizes .zero f) (hi : L.realizes .infinity g) :
    ∃ H : Sheaf coeff k, ∀ (K : Type) [Field K] [Finite K] [CharP K 3]
        (y : k[X] →+* K) (w : W K⸨X⸩),
      let b := Units.map (y.comp Polynomial.C).toMonoidHom c
      H.trace .zero y w = LinearMap.trace ℂ _ ((directImage r hr hp b (f K y)).ρ w) ∧
      H.trace .infinity y w = LinearMap.trace ℂ _ ((directImage r hr hp b⁻¹ (g K y)).ρ w)

end Classical

theorem extension_line (o : Source) (χ : ContinuousQuasiChar k⸨X⸩) :
    ∃ (L : Line k) (τ : ContinuousQuasiChar k⸨X⸩),
      QuasiCharTrivialOnUnitFiltration k⸨X⸩ τ 1 ∧
      L.realizes o (constantFamily χ) ∧ L.realizes (other o) (constantFamily τ) := by
  obtain ⟨μ,hμ,hv⟩ := exists_unramified_value k⸨X⸩ (parameterUnit k) (parameterUnit_ord k)
    (χ (parameterUnit k))
  have hf := finite_of_uniformizer _ (χ / μ) (parameterUnit k) (parameterUnit_ord k) (by
    change χ _ / μ _ = 1
    rw [hv,div_self'])
  obtain ⟨M,τ,hτ,hz,hi⟩ := katz o _ hf
  let C : Line k := Line.constant (μ (parameterUnit k))
  have hC (u : Source) (g : W k⸨X⸩) : C.value u (Deformation.origin k) g = μ (recMap _ g) := by
    rw [Line.value,Deformation.origin,degree_eval,pow_one]
    change μ (parameterUnit k) ^ unitOrder _ (recMap _ g) * 1 = _
    conv_rhs => rw [Evaluation.decompose (recMap _ g),map_mul,map_zpow,
      hμ _ ((mem_unitGroup_iff_ord_eq_zero _ _).mpr (Evaluation.unitPart_ord _))]
  refine ⟨(C.mul M).freeze,μ * τ,?_,Line.realizes_freeze _ _ _ ?_,Line.realizes_freeze _ _ _ ?_⟩
  · intro u hu
    rw [ContinuousMonoidHom.mul_apply,hμ u (unitFiltration_le_unitGroup _ 1 hu),hτ u hu,one_mul]
  · intro g
    rw [Line.mul_value,hC,hz]
    exact mul_div_cancel _ _
  · intro g
    rw [Line.mul_value,hC,hi]
    rfl

theorem source_line (D : Deformation k) :
    ∃ (L : Line k) (τ : ContinuousQuasiChar k⸨X⸩),
      QuasiCharTrivialOnUnitFiltration k⸨X⸩ τ 1 ∧
      L.realizes .zero (constantFamily τ) ∧
      L.realizes .infinity (fun _ _ _ _ y => D.inducing y) := by
  obtain ⟨M,τ,hτ,hi,h₀⟩ := extension_line .infinity (D.Γ / character D.a)
  change M.realizes .zero (constantFamily τ) at h₀
  obtain ⟨N,hz,hn⟩ := polar_line D
  refine ⟨M.mul N,τ,hτ,?_,?_⟩
  · intro K _ _ _ y g
    rw [Line.mul_value,h₀ K y g,hz K y g]
    exact mul_one _
  · intro K _ _ _ y g
    rw [Line.mul_value,hi K y g,hn K y g]
    rfl

def sourcePiece (D : Deformation k) (y : k[X] →+* K) : Piece K :=
  let c := Units.map (y.comp Polynomial.C).toMonoidHom D.c
  let h := input_properties D.m D.hp c _ (D.sw_inducing y)
  ⟨input D.m D.hp c (D.inducing y), h.1,h.2.1⟩

theorem source_spec (D : Deformation k) (y : k[X] →+* K) :
    (sourcePiece D y).rank = r D.m ∧ (sourcePiece D y).ram = D.m := by
  exact (input_properties D.m D.hp _ _ (D.sw_inducing y)).2.2.2

abbrev Fixed (k : Type) [Field k] :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3], (k →+* K) → Germ K

def spread (T : Fixed k) : Family k := fun K _ _ _ y => T K (y.comp Polynomial.C)

theorem source_family (D : Deformation k) :
    ∃ T : Fixed k, (∀ (K : Type) [Field K] [Finite K] [CharP K 3] (f : k →+* K),
       Germ.rank (T K f) = r D.m ∧ Germ.ram (T K f) = 0) ∧
      Both coeff (spread T) (fun _ _ _ _ y => [sourcePiece D y]) := by
  obtain ⟨L,τ,hτ,h₀,hi⟩ := source_line D
  have aux (K : Type) [Field K] [Finite K] [CharP K 3] (f : k →+* K) :=
    tame_directImage (r D.m) (r_pos D.m D.hp) (r_prime_to_three D.m D.hp)
      (Units.map f.toMonoidHom D.c) (baseChange f τ) (baseChange_tame f τ hτ)
  choose T ht hw he using aux
  obtain ⟨H,hH⟩ := finite_image _ (r_pos _ D.hp) (r_prime_to_three _ D.hp) D.c L _ _ h₀ hi
  refine ⟨T,fun K _ _ _ f => ⟨ht K f,hw K f⟩,H,?_,?_⟩
  · intro K _ _ _ y g
    exact (he K _ g).trans (hH K y g).1.symm
  · intro K _ _ _ y g
    have h := (hH K y g).2
    rw [directImage_eq_input D.m D.hp D.hpos] at h
    dsimp only [Germ.tr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [add_zero]
    exact h.symm

end
end GL3LLC.Fourier.Geometry
