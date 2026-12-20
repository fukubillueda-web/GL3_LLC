import GL3LLC.Main

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.RayLine

open LaurentConstants

noncomputable section
variable {k K : Type} [Field k] [Finite k] [Field K] [Finite K]

/-- In u = 1/X the degree d cycle of a K-point x, with all conjugates
counted even when x lies in a proper subfield. -/
def PointCycle (f : k →+* K) (x : Kˣ) (H : k[X]) : Prop :=
  letI := f.toAlgebra
  H.map f = ∏ σ : K ≃ₐ[k] K, (Polynomial.X - Polynomial.C (σ ((x : K)⁻¹)))

omit [Finite k] in
theorem pointCycle_exists (f : k →+* K) (x : Kˣ) :
    ∃ H : k[X], PointCycle f x H := by
  letI := f.toAlgebra
  let G := fun σ : K ≃ₐ[k] K => Polynomial.X - Polynomial.C (σ ((x : K)⁻¹))
  change (∏ σ, G σ) ∈ (Polynomial.mapRingHom f).range
  apply (Polynomial.mem_map_range f).mpr
  intro j
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := k) _).mpr
  intro τ
  have h : (∏ σ, G σ).map τ.toRingEquiv.toRingHom = ∏ σ, G σ := by
    simp only [G, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Equiv.prod_comp (Equiv.mulLeft τ) G
  exact ((Polynomial.coeff_map τ.toRingEquiv.toRingHom j).symm.trans
    (congrArg (fun P : K[X] => P.coeff j) h))

omit [Finite k] in
theorem PointCycle.monic_degree {f : k →+* K} {x : Kˣ} {H : k[X]}
    (h : PointCycle f x H) : H.Monic ∧ H.natDegree = constDegree f := by
  letI := f.toAlgebra
  change H.map f = _ at h
  rw [← Polynomial.monic_map_iff (f := f), ← Polynomial.natDegree_map f, h]
  refine ⟨Polynomial.monic_prod_X_sub_C _ _, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

omit [Finite k] [Finite K] in
private theorem map_eval (f : k →+* K) (H : k[X]) :
    WittLift.map f (polynomialEval k H) = polynomialEval K (H.map f) := by
  have he : (WittLift.map f).comp (polynomialEval k) =
      (polynomialEval K).comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_C,
        polynomialEval,polynomialEval,Polynomial.coe_eval₂RingHom,Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C,Polynomial.eval₂_C,HahnSeries.C_apply,HahnSeries.C_apply,map_single]
    rw [RingHom.comp_apply,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_X,
      polynomialEval,polynomialEval,Polynomial.coe_eval₂RingHom,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X,Polynomial.eval₂_X,parameterUnit_val,parameterUnit_val,map_single,
      map_one]
  exact DFunLike.congr_fun he H

omit [Finite k] in
/-- Norm of the monic polynomial in the reciprocal coordinate. -/
theorem PointCycle.norm {f : k →+* K} {x : Kˣ} {H : k[X]} (h : PointCycle f x H) :
    normUnits k⸨X⸩ (Extension f)
      (polynomialUnit (Polynomial.X - Polynomial.C ((x : K)⁻¹))) = polynomialUnit H := by
  letI := f.toAlgebra
  let e : (K ≃ₐ[k] K) ≃ (Extension f ≃ₐ[k⸨X⸩] Extension f) := Extension.autEquiv f
  let P : K[X] := Polynomial.X - Polynomial.C ((x : K)⁻¹)
  have hN : Algebra.norm k⸨X⸩ (Extension.identify f (polynomialEval K P)) =
      polynomialEval k H := by
    apply (algebraMap k⸨X⸩ (Extension f)).injective
    rw [Algebra.norm_eq_prod_automorphisms,
      ← Equiv.prod_comp e (fun σ => σ (Extension.identify f (polynomialEval K P))),
      Extension.algebraMap_apply, map_eval]
    change H.map f = _ at h
    rw [h,map_prod,map_prod]
    apply Finset.prod_congr rfl
    intro σ _
    unfold P
    rw [show e σ = Extension.liftAut f σ from rfl,Extension.liftAut_apply,map_eval,
      Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  apply Units.ext
  rw [coe_normUnits,norm_apply,polynomialUnit_val _ h.monic_degree.1.ne_zero]
  have hu : ((polynomialUnit P : K⸨X⸩ˣ) : K⸨X⸩) = polynomialEval K P :=
    polynomialUnit_val _ (Polynomial.monic_X_sub_C _).ne_zero
  rw [← hu] at hN
  exact hN

/-- The unit 1 − xt in the constant extension. -/
def principalFactor (x : Kˣ) : K⸨X⸩ˣ :=
  constantUnit K (-x) * polynomialUnit (Polynomial.X - Polynomial.C ((x : K)⁻¹))

omit [Finite K] in
theorem principalFactor_val (x : Kˣ) :
    (principalFactor x : K⸨X⸩) = 1 - (constantUnit K x : K⸨X⸩) * (parameterUnit K : K⸨X⸩) := by
  rw [principalFactor,Units.val_mul,polynomialUnit_val _ (Polynomial.monic_X_sub_C _).ne_zero,
    map_sub,polynomialEval,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X,Polynomial.eval₂_C,constantUnit_coe,constantUnit_coe,Units.val_neg,
    ← HahnSeries.C_apply,← HahnSeries.C_apply,map_neg,mul_sub,neg_mul,neg_mul,← map_mul,
    mul_inv_cancel₀ x.ne_zero,map_one]
  ring

/-- The closed-point formula, including the factor from −x.
No primitive element hypothesis is needed on x. -/
theorem point_trace {f : k →+* K} {x : Kˣ} {H : k[X]} (h : PointCycle f x H)
    (L : RayLine k) :
    letI := f.toAlgebra
    L.trace H = L.origin (parameterUnit k) ^ constDegree f *
      L.origin (constantUnit k (normUnits k K (-x))) *
      (baseChange f L.origin (principalFactor x))⁻¹ := by
  letI := f.toAlgebra
  obtain ⟨hm,hd⟩ := h.monic_degree
  rw [L.cycle_formula H hm,hd,principalFactor,map_mul,baseChange_constant,
    baseChange_apply,h.norm]
  rw [← div_eq_mul_inv,mul_comm (L.origin (constantUnit k _)) (L.origin (polynomialUnit H)),
    mul_div_mul_comm,div_self',mul_one]

/-- Constant-term-one normalization, including the leading coefficient.
The equivalence covers every effective cycle away from 0 of positive degree. -/
theorem normalized_trace (L : RayLine k) (m : ℕ) (p : Fin m → k) (a : kˣ) :
    L.trace (cycleEquiv k m (p,a)).val =
      L.origin (parameterUnit k) ^ (m+1) * L.origin (constantUnit k a) *
        (L.origin (cycleUnit m p a).val)⁻¹ := by
  let Q := cycleEquiv k m (p,a)
  rw [L.cycle_formula _ Q.property.1, Q.property.2.1, polynomialUnit_cycleEquiv, map_div,
    div_eq_mul_inv, inv_div, div_eq_mul_inv, mul_assoc]

open Filter Topology HahnSeries

/-- Decode the tame endpoint of the ray line as an actual continuous
quasi-character in the reciprocal parameter X. Together with the
origin this gives both local monodromies of the extension. -/
theorem germs (χ : ContinuousQuasiChar k⸨X⸩) :
    let L := extend χ
    L.origin = χ ∧ ∃ η : ContinuousQuasiChar k⸨X⸩,
      QuasiCharTrivialOnUnitFiltration _ η 1 ∧
      η (parameterUnit k) = L.scalar ∧ ∀ a : kˣ, η (constantUnit k a) = L.angular a := by
  intro L
  let leading : k⸨X⸩ →* k :=
    ⟨⟨HahnSeries.leadingCoeff, leadingCoeff_one⟩, fun x y => leadingCoeff_mul x y⟩
  let η : k⸨X⸩ˣ →* ℂˣ :=
    { toFun := fun x => L.scalar ^ (x : k⸨X⸩).order * L.angular (Units.map leading x)
      map_one' := by rw [Units.val_one, order_one, zpow_zero, map_one, map_one, one_mul]
      map_mul' := fun x y => by
        rw [Units.val_mul,order_mul x.ne_zero y.ne_zero,zpow_add,map_mul,map_mul,mul_mul_mul_comm] }
  have ht (u : k⸨X⸩ˣ) (hu : u ∈ unitFiltration k⸨X⸩ 1) : η u = 1 := by
    have ho := (mem_unitGroup_iff_ord_eq_zero _ _).mp (unitFiltration_le_unitGroup _ _ hu)
    rw [WittPolar.ord_laurent u.ne_zero,← WithTop.coe_zero, WithTop.coe_eq_coe] at ho
    have h₀ := coeff_zero_of_mem_lattice k
      ((mem_unitFiltration_succ_iff_sub_mem_lattice _ 0 _).mp hu) (i := 0) (by decide)
    rw [coeff_sub,sub_eq_zero] at h₀
    have h₁ : Units.map leading u = 1 := by
      apply Units.ext
      change (u : k⸨X⸩).leadingCoeff = 1
      rw [leadingCoeff_eq,ho,h₀]
      simp
    change L.scalar ^ (u : k⸨X⸩).order * L.angular (Units.map leading u) = 1
    rw [ho,h₁,zpow_zero,map_one,one_mul]
  have hc : Continuous η := by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt,map_one,tendsto_def]
    intro S hS
    apply (unitFiltration_hasBasis_nhds_one _).mem_iff.mpr
    refine ⟨0,trivial,fun u hu => ?_⟩
    change η u ∈ S
    rw [ht u hu]
    exact mem_of_mem_nhds hS
  refine ⟨rfl,⟨η,hc⟩,ht,?_,?_⟩
  · have h₁ : Units.map leading (parameterUnit k) = 1 := by
      apply Units.ext
      change (parameterUnit k : k⸨X⸩).leadingCoeff = 1
      rw [parameterUnit_val,leadingCoeff_eq,order_single one_ne_zero,coeff_single_same]
    change L.scalar ^ (parameterUnit k : k⸨X⸩).order * L.angular (Units.map leading _) = _
    rw [h₁,parameterUnit_val,order_single one_ne_zero,zpow_one,map_one,mul_one]
  intro a
  have h₁ : Units.map leading (constantUnit k a) = a := by
    apply Units.ext
    change (constantUnit k a : k⸨X⸩).leadingCoeff = _
    rw [constantUnit_coe,leadingCoeff_eq,order_single a.ne_zero,coeff_single_same]
  change L.scalar ^ (constantUnit k a : k⸨X⸩).order * L.angular (Units.map leading _) = _
  rw [h₁,constantUnit_coe,order_single a.ne_zero,zpow_zero,one_mul]

end
end GL3LLC.Fourier.RayLine

namespace GL3LLC.Fourier

open LaurentEmbedding LaurentEmbedding.Extension WittPolar
noncomputable section

/-- The separable-open induction formula also covers the permitted
length s = 1. Shift by Verschiebung only for the Legendre calculation,
leaving the two characters, their differential and the field unchanged. -/
theorem deformed_induction_all_lengths
    {k K : Type} [Field k] [CharP k 3] [Field K] [Finite K] [CharP K 3] {n : ℕ}
    (a : WittPolar.Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l)
    (f : k[X] →+* K) (τ : ContinuousQuasiChar K⸨X⸩)
    (hτ : QuasiCharTrivialOnUnitFiltration _ τ 1) (hf : f (deformedL a m e l) ≠ 0) :
    let T := WittLift.map f (deformedT a m e l c)
    let Γ := deformedGamma a e l f τ
    let ξ := deformedXi a m e l ha hm hpos hp f τ
    let c' := Units.map (f.comp Polynomial.C).toMonoidHom c
    ∃ (hT : 0 < T.order) (hs : Algebra.IsSeparable K⸨X⸩ (Extension T hT)) (hΓ : sw Γ = m),
      letI := hs
      Nonempty (sigma m hp c' Γ hΓ ≅ cubicSigma T hT ξ) := by
  intro T Γ ξ c'
  obtain ⟨hB,ht,hprod,hfil,_,hD,hgen⟩ :=
    deformed_specialization a m e l c ha hm hpos hp he hml hl f
  obtain ⟨hrep,_,hγ,hΓ,_⟩ := deformed_characters a m e l c ha hm hpos hp he hml hl f τ hτ
  have hT : 0 < T.order := by rw [order_of_cubic_parameter _ ht]; decide
  have hd := (hgen hf).1
  refine ⟨hT,(separable_iff T hT).mpr
    (derivative_ne_zero_of_order_three T (order_of_cubic_parameter _ hd)),hΓ,
    generic_induction m hpos hp c' T _ (rational_deformedT a m e l c ha hm hpos hp f)
      hT ht hd hB hprod (WittPolar.extend 1 _) (by omega) ((fil_extend_iff 1 _ m).mpr hfil)
        ?_ Γ ξ hΓ ?_ _ hγ⟩
  · rwa [← extend_last,← extend_add,D_extend]
  · rwa [Represents,character_extend]

end
end GL3LLC.Fourier

namespace GL3LLC.Fourier.LinearFamily
open AffineEtale LocalWeil MonomialInduction FiniteGaloisRepresentations CubicInductionConstant
noncomputable section

/-- The geometric base point in the y-coordinate. -/
def minusOne (k : Type) [Field k] : LaurentPolynomial k →+* k :=
  LaurentPolynomial.eval₂ (RingHom.id k) (-1)

variable {k : Type} [Field k] [Finite k]

def localLoop (o : Source) (g : W k⸨X⸩) : Loop (geometricPoint (minusOne k)) :=
  let a := LaurentPolynomial.eval₂ (HahnSeries.C : k →+* k⸨X⸩)
    (match o with | .zero => parameterUnit k | .infinity => (parameterUnit k)⁻¹)
  Loop.transport (path_exists (geometricPoint (minusOne k)) (geometricPoint a)).some
    (galoisLoop a g.val)

/-- Lissity for the chosen coefficient comparison, after a constant Weil
twist. The prime can be different for different residue characteristics. -/
def Adic (p : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Loop (geometricPoint (minusOne k)) →* Module.End ℂ V) : Prop :=
  let b := Module.finBasis ℂ V
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (ι : ℂ ≃+* PadicAlgCl ℓ), ℓ ≠ p ∧
    (∀ i j, Continuous (fun g => ι (LinearMap.toMatrix b b (ρ g) i j))) ∧
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∀ g i j, ι (LinearMap.toMatrix b b (ρ g) i j) ∈ E

variable {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (χ : LocalQuasiCharData k⸨X⸩)

local notation "V" => lineRep (lift k⸨X⸩ χ.character)
local notation "H" => PolynomialStalk.stalk χ (residuePsi k ψ) Polynomial.X

/-- Laumon, Transformation de Fourier (1987), §2.5.5, pp. 167–168,
first two displays and paragraph following them, and Definition 1.2.1.1.
Use the rank-one ray line in u = 1/X, extended by zero at u = 0. It is
tame at u = ∞ by construction. A constant twist μ gives finite image.
The generic representation of its transform on the torus is tame at
y = 0 and is the first local vanishing cycle at y = ∞, with z = 1/y.
At the base point y = −1, compact base change and projection formula
(SGA 4 XVII 5.2.6, 5.2.9) give the same space with the scalar μ(Fr).
No determinant or epsilon formula is included. -/
axiom Classical.lisse_germ (hψ : ψ ≠ 1)
    (μ : W k⸨X⸩ →* ℂˣ) (hu : unramified k⸨X⸩ μ) (hs : smooth k⸨X⸩ (twist V μ))
    (hf : Set.Finite (Set.range (twist V μ).ρ)) :
    ∃ ρ : Loop (geometricPoint (minusOne k)) →* Module.End ℂ ((H).H 1),
      Adic p ρ ∧ ρ (frobenius (minusOne k)) = (μ (atParameter k) : ℂ) • (H).Fr.toLinearMap ∧
      (∀ g : wildInertia k⸨X⸩, ρ (localLoop .zero (wildMap _ g)) = 1) ∧
      ∃ e : Laumon.cycles k ψ .zero (twist V μ) ≃ₗ[ℂ] (H).H 1, ∀ g,
        ρ (localLoop .infinity g) = e.conj ((Laumon.cycles k ψ .zero (twist V μ)).ρ g)

include hψ in
/-- Full monodromy and determinant evaluation, including the unramified
part of an arbitrary quasi-character. The determinant calculation is
independent of the lissity input. -/
theorem cohomology :
    let R := transform k ψ .zero V (smooth_line _ χ) (irreducible_line _ χ)
    Module.finrank ℂ ((H).H 1) = χ.conductor - 1 + 1 ∧
    lineD ψ χ = LinearMap.det (H).Fr.toLinearMap ∧
    ∃ (α : W k⸨X⸩ →* ℂˣ) (ρ : Loop (geometricPoint (minusOne k)) →* Module.End ℂ ((H).H 1)),
      unramified k⸨X⸩ α ∧ Adic p ρ ∧
      (α (atParameter k) : ℂ) • ρ (frobenius (minusOne k)) = (H).Fr.toLinearMap ∧
      (∀ g : wildInertia k⸨X⸩,
        (α (wildMap _ g) : ℂ) • ρ (localLoop .zero (wildMap _ g)) = 1) ∧
      (∀ g, recMap k⸨X⸩ g ∈ unitFiltration k⸨X⸩ 1 →
        LinearMap.det ((α g : ℂ) • ρ (localLoop .infinity g)) = 1) ∧
      ∃ e : R ≃ₗ[ℂ] (H).H 1, ∀ g,
        (α g : ℂ) • ρ (localLoop .infinity g) = e.conj (R.ρ g) := by
  intro R
  have hX : ¬ ringChar k ∣ (Polynomial.X : k[X]).natDegree := by
    rw [Polynomial.natDegree_X,ringChar.eq k p]
    exact (Fact.out : p.Prime).not_dvd_one
  have hd := (PolynomialStalk.dimension χ _ (residuePsi_ne_one k ψ hψ)
    Polynomial.X (by simp) hX).2.2
  rw [Polynomial.natDegree_X] at hd
  let μ := normalize k V (smooth_line _ χ) (irreducible_line _ χ)
  obtain ⟨hu,hs,hf⟩ := normalize_spec k V (smooth_line _ χ) (irreducible_line _ χ)
  obtain ⟨ρ,ha,hr,hz,e,he⟩ := Classical.lisse_germ ψ χ hψ μ hu hs hf
  have hα : unramified k⸨X⸩ μ⁻¹ := fun g hg => by rw [MonoidHom.inv_apply,hu g hg,inv_one]
  have hg (g) : ((μ⁻¹) g : ℂ) • ρ (localLoop .infinity g) = e.conj (R.ρ g) := by
    rw [he,← map_smul]
    rfl
  refine ⟨hd,(Stationary.linear_stalk ψ hψ χ).symm,μ⁻¹,ρ,hα,ha,?_,?_,?_,e,hg⟩
  · rw [hr,smul_smul,← Units.val_mul,MonoidHom.inv_apply,inv_mul_cancel,Units.val_one,one_smul]
  · intro g
    rw [hz,hα (wildMap _ g) g.val.property,Units.val_one,one_smul]
  intro g hw
  rw [hg]
  refine (LinearMap.det_conj (R.ρ g) (show R ≃ₗ[ℂ] (H).H 1 from e)).trans ?_
  exact congrArg Units.val (transform_zero_det_tame k ψ hψ V
    (smooth_line _ χ) (irreducible_line _ χ) g hw)

end
end GL3LLC.Fourier.LinearFamily

namespace GL3LLC.Fourier.RelativeBasis
open AffineEtale LocalWeil Geometry CubicInductionConstant

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {B : ℕ → Type*} [∀ i, CommGroup (B i)] [∀ i, TopologicalSpace (B i)]
  [∀ i, DiscreteTopology (B i)]

/-- Compatible finite coefficient reductions for any prime. In the tame
case one may take the local argument to be the parameter itself.
Uniqueness at each precision gives equality on the fundamental group.
The Frobenius formula is preserved under any affine domain base change. -/
theorem compatible_evaluation
    (χ : ∀ i, Character (genericPoint (Punctured k[X])) (B i))
    (f : ∀ i, LocalCharacters k (B i)) (r : ∀ i, B (i+1) →* B i)
    (he : ∀ i (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (w : W K⸨X⸩),
      (χ i).val (germ y w) = f i K y (recMap K⸨X⸩ w))
    (hr : ∀ i (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      (r i).comp (f (i+1) K y) = f i K y)
    (g : ∀ (K : Type) [Field K] [Finite K] [CharP K 3], (k[X] →+* K) → K⸨X⸩ˣ)
    (hg :
      (∀ i (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        g K y = parameterUnit K ∧ ∀ u ∈ unitFiltration K⸨X⸩ 1, f i K y u = 1) ∨
      (∃ (a : (Punctured k[X])ˣ) (c : ℕ),
        ∀ i (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
          g K y = Units.map (specialize y).toMonoidHom a ∧
          ∀ u ∈ unitFiltration K⸨X⸩ (c+1), f i K y u = 1)) :
    ∃ L : ∀ i, Character (genericPoint k[X]) (B i),
      (∀ i, (r i).comp (L (i+1)).val = (L i).val) ∧
      ∀ i (S : Type) [CommRing S] [IsDomain S] (a : k[X] →+* S) (t : Point S)
        (K : Type) [Field K] [Finite K] [CharP K 3] (y : S →+* K),
        ((L i).pull a t).value y = f i K (y.comp a) (g K (y.comp a)) := by
  have h (i : ℕ) : ∃ L : Character (genericPoint k[X]) (B i),
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        L.value y = f i K y (g K y) := by
    rcases hg with ht | ⟨a,c,hb⟩
    · obtain ⟨L,hL⟩ := tame_section (χ i) (f i) (he i) (fun K _ _ _ y => (ht i K y).2)
      refine ⟨L,?_⟩
      intro K _ _ _ y
      rw [(ht i K y).1, hL]
    obtain ⟨L,hL⟩ := evaluate (χ i) (f i) (he i) c (fun K _ _ _ y => (hb i K y).2) a
    refine ⟨L,?_⟩
    intro K _ _ _ y
    rw [(hb i K y).1,hL]
  choose L hL using h
  refine ⟨L, ?_, ?_⟩
  · intro i
    let A : Character (genericPoint k[X]) (B i) :=
      ⟨(r i).comp (L (i+1)).val, (show Continuous (r i) from continuous_of_discreteTopology).comp (L (i+1)).property⟩
    refine congrArg Subtype.val (unique A (L i) ?_)
    intro K _ _ _ y
    change r i ((L (i+1)).value y) = _
    rw [hL,hL,← MonoidHom.comp_apply,hr]
  intro i S _ _ a t K _ _ _ y
  rw [Character.value_pull,hL]

end GL3LLC.Fourier.RelativeBasis

namespace GL3LLC.WittPolar
open HahnSeries

/-- The exact logarithmic identity already over the relative Laurent
ring, before any specialization. Clear the denominator using the
displayed invertibility of the relative base parameter. -/
theorem relative_residual {k : Type} [Field k] [CharP k 3] {n : ℕ}
    (a : Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l) :
    let B := deformedBeta a m e l
    let T := deformedT a m e l c
    let C := deformed a e l + ringLast n B
    IsUnit T ∧ RingFil (m-1) C ∧
      relativeD C * T = -B * LaurentSeries.derivative k[X] T := by
  intro B T C
  obtain ⟨g,hg⟩ := exists_critical_leading a m ha hm hpos hp
  have hprod : T * B = WittLift.map Polynomial.C (criticalB m c) := by
    rw [criticalB,map_single]
    exact familyT_mul _ _ _ _ c g (order_critical a m ha hm (by omega) hp) hg
  refine ⟨?_,deformed_residual_fil a m e l ha hm (by omega) hp he hml,?_⟩
  · refine isUnit_iff_exists_inv.mpr ⟨B * WittLift.map Polynomial.C (criticalB m c)⁻¹,?_⟩
    rw [← mul_assoc,hprod,← map_mul,mul_inv_cancel₀ (criticalB_ne_zero _ _),map_one]
  have hdb : LaurentSeries.derivative k[X] (T*B) = -relativeD (deformed a e l) * T := by
    apply mul_left_cancel₀ (single_ne_zero (a := (1 : ℤ)) (one_ne_zero : (1 : k[X]) ≠ 0))
    have h := congrArg (WittLift.map (Polynomial.C : k →+* k[X])) (euler_criticalB m c)
    rw [Fourier.euler,map_mul,map_single,map_one,WittLift.map_derivative,map_mul,map_neg,map_natCast,
      ← hprod] at h
    have h' : single 1 1 * relativeD (deformed a e l) = (m : k[X]⸨X⸩) * B :=
      deformed_identity a m e l hp he hml hl
    rw [h]
    linear_combination T * h'
  rw [WittLift.derivative_mul] at hdb
  unfold C
  rw [relativeD_add,relativeD_ringLast]
  linear_combination hdb

end GL3LLC.WittPolar

namespace GL3LLC.Fourier.Component
open CategoryTheory CategoryTheory.Limits

section
variable {Y U : Type*} [Category Y] [Category U]
  {E : U ⥤ Y} {R : Y ⥤ U} {P : U ⥤ Y}
  (H : Y ⥤ ModuleCat.{0} ℂ) (e : E ⊣ R) (p : R ⊣ P)
  {A : Y} {L : U} (s : R.obj A ≅ L)

/-- For any open immersion put E = j!, R = j*, P = Rj*, A = nearby cycles
on the proper exceptional fiber and H = H¹. Smooth base change supplies
s, and extension by zero gives the invertible unit. The right side is
the map forgetting supports. -/
theorem open_composite (b : L ≅ R.obj (E.obj L)) (hb : b.hom = e.unit.app L) :
    (H.map (p.homEquiv A L s.hom)).hom.comp (H.map ((e.homEquiv L A).symm s.inv)).hom =
      (H.map (p.homEquiv (E.obj L) L b.inv)).hom := by
  rw [← ModuleCat.hom_comp,← H.map_comp,← p.homEquiv_naturality_left]
  have h : R.map ((e.homEquiv L A).symm s.inv) ≫ s.hom = b.inv := by
    apply (cancel_epi b.hom).mp
    erw [← Category.assoc,b.hom_inv_id,hb,← e.homEquiv_unit,Equiv.apply_symm_apply,s.inv_hom_id]
  rw [h]

variable {U' : Type*} [Category U'] {E' : U' ⥤ Y} {R' : Y ⥤ U'}
  (e' : E' ⊣ R') {L' : U'} (s' : R'.obj A ≅ L')

/-- For two disjoint opens the restriction of extension by zero vanishes.
Adjunction then forces the cross-composite to be zero. -/
theorem open_disjoint [HasZeroMorphisms Y] [H.PreservesZeroMorphisms]
    (hz : IsZero (R.obj (E'.obj L'))) :
    (H.map (p.homEquiv A L s.hom)).hom.comp (H.map ((e'.homEquiv L' A).symm s'.inv)).hom = 0 := by
  have h : (e'.homEquiv L' A).symm s'.inv ≫ p.homEquiv A L s.hom = 0 :=
    (p.homEquiv (E'.obj L') L).symm.injective (hz.eq_of_src _ _)
  rw [← ModuleCat.hom_comp,← H.map_comp,h,H.map_zero,ModuleCat.hom_zero]

end
end GL3LLC.Fourier.Component

namespace GL3LLC.Fourier
open LocalWeil WittPolar LaurentEmbedding TamePower Quartic Component MonomialInduction
open scoped GL3LLC.Fourier

variable {k : Type} [Field k] [Finite k] [CharP k 3]

/-- Existence and both component isomorphisms for the small parameter.
Taking a = 1 uses the original target. The same result holds after
any of the tame substitutions used in descent. The compact cohomology
carries the transport on the displayed sheet, with the Gaussian line
restored on the nearby group. -/
theorem quartic_component_maps {m n : ℕ} (hp : ¬ 3 ∣ m) (hm : m = 1 ∨ m = 2)
    (c : kˣ) (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = m)
    (w : WittPolar.Vector k n) (hw : Standard w) (he : weight w = m) (hr : Represents w Γ)
    (a : ℕ) (ha : 0 < a) (hmod : a ≡ 1 [MOD 3]) :
    letI := separable_of_modEq k a ha hmod
    ∃ (P : Profile k m) (τ : ContinuousQuasiChar k⸨X⸩)
      (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra k⸨X⸩ L) (_ : ValuativeExtension k⸨X⸩ L)
      (_ : Module.Finite k⸨X⸩ L) (_ : CharP L 3) (_ : CharP (ResidueField L) 3)
      (u : L) (D : ChartData L) (h : OnSource P a c L u D) (i : L →ₐ[k⸨X⸩] Ω k),
      let S := P.down a c
      let j := inject S τ h.frame i (lowerSheet D)
      let M := Component.Classical.nearby S τ
      critical w m = P.beta ∧ Γ = τ * asChar k P.wild ∧
      Algebra.Smooth (ringOfIntegers L) (blowupChart L h.b h.r) ∧
      h.frame.reduction.Clean 3 ∧ Function.Bijective j ∧
      Function.Bijective (read S τ h.frame i (lowerSheet D)) ∧
      Nonempty (restrict k⸨X⸩ (FieldExt k a ha) (sigma m hp c Γ hΓ) ≅ twist M (Q k)⁻¹) ∧
      ∀ g : W k⸨X⸩, ∃ hg : h.frame.Stable i g,
        (M.ρ g).comp j = j.comp (Component.Classical.transport τ h.frame i g
          (h.frame.shift i (lowerSheet D) g hg)) := by
  letI := separable_of_modEq k a ha hmod
  have hpos : 0 < m := by omega
  have hT := order_of_cubic_parameter _ (ord_criticalT w m c hw he.symm hpos hp)
  have hTp : 0 < (criticalT w m c).order := by omega
  obtain ⟨U,V,hU,_,_,hu,hv,ht,_,_⟩ := exists_square a ha
    (by unfold Nat.ModEq at hmod; omega) _ hTp hT m hp _ (ord_critical w m hw he.symm hpos hp)
  obtain ⟨P,τ,_,hc,hτ,hq⟩ := Profile.of_parameter w hw he hm Γ hr
  rw [criticalT,hc] at ht
  obtain ⟨L,_,_,_,_,_,_,_,hL,u,D,h⟩ := P.finite_chart a ha hmod c U hU hu V hv ht
  haveI : CharP (ResidueField L) 3 := by
    have heq : ringChar (ResidueField L) = 3 :=
      (residueCharacteristic_extension_eq k⸨X⸩ L).trans (ringChar.eq _ 3)
    rw [← heq]
    exact ringChar.charP _
  let i : L →ₐ[k⸨X⸩] Ω k := IsAlgClosed.lift
  have hR := P.down_presents a c ha hmod hp τ hτ Γ hq hΓ
  have hd := (raw_properties m hp c Γ hΓ).2.2.1
  obtain ⟨hj,hread⟩ := h.component_iso i τ hR hd
  obtain ⟨e⟩ := Component.Classical.finite_projection _ τ hR (as_line _)
  refine ⟨P,τ,L,_,_,_,_,_,_,_,hL,_,u,D,h,i,hc,hq,h.smooth_chart,h.clean,hj,hread,
    normalize_iso k a ha hmod (raw m hp c Γ hΓ) _ ⟨e.symm⟩, ?_⟩
  intro g
  have hg := h.invariant i τ hR hd g
  exact ⟨hg,intertwining _ τ h.frame i (lowerSheet D) hR.1 hτ h.frame_good
    h.down_fits g hg (h.down_preserves i g hg)⟩

end GL3LLC.Fourier

namespace GL3LLC.Fourier
open LocalWeil WittPolar LaurentEmbedding LaurentEmbedding.Extension TamePower Quartic
open GodementJacquet
open scoped GL3LLC.Fourier

variable {k : Type} [Field k] [Finite k] [CharP k 3]

/-- The whole tame square for a normalized small input, without the
choice of either source substitution or any conductor assumption on
the pullback. All permissible Witt lengths and all degrees congruent
to one modulo three are allowed. -/
theorem normalized_tame_cover {m n : ℕ} (hp : ¬ 3 ∣ m) (hm : m = 1 ∨ m = 2)
    (c : kˣ) (w : WittPolar.Vector k n) (hw : Standard w) (he : weight w = m)
    (hT : 0 < (criticalT w m c).order) (h3 : (criticalT w m c).order = 3)
    (hn : critical w m ≠ 0) (ξ : ContinuousQuasiChar k⸨X⸩)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
    (had : CubicAdapted (criticalT w m c) hT h3 m (critical w m) ξ I χ)
    (hr : Represents w (gamma m hp (critical w m) hn ξ))
    (a : ℕ) (ha : 0 < a) (hmod : a ≡ 1 [MOD 3]) :
    letI := separable_of_modEq k a ha hmod
    let hp' := Nat.prime_three.not_dvd_mul (show ¬ 3 ∣ a by unfold Nat.ModEq at hmod; omega) hp
    let Γ := gamma m hp (critical w m) hn ξ
    ∃ (hΓ : sw Γ = m) (U V : k⸨X⸩) (hU : 0 < U.order) (hV : 0 < V.order)
      (hv : V.order = 3) (c' : kˣ) (J : Subgroup (Group3 k⸨X⸩)) (η : J →* ℂˣ)
      (hΓ' : sw (normLine U hU Γ) = a*m),
      let B := embed U hU (critical w m)
      let R : FDRep ℂ (W k⸨X⸩) := restrict k⸨X⸩ (FieldExt k a ha) (sigma m hp c Γ hΓ)
      let S := sigma (a*m) hp' c' (normLine U hU Γ) hΓ'
      U.order = (a:ℤ) ∧ V * B = criticalB (a*m) c' ∧
      (∀ x, embed U hU (embed (criticalT w m c) hT x) =
        embed V hV (embed (param k a) (positive k a ha) x)) ∧
      CubicAdapted V hV hv (a*m) B (normLine U hU ξ) J η ∧
      gamma (a*m) hp' B ((map_ne_zero_iff _ (embed U hU).injective).mpr hn) (normLine U hU ξ)
        = normLine U hU Γ ∧
      Nonempty (R ≅ S) ∧ Module.finrank ℂ R = 3 ∧ Module.finrank ℂ S = 3 ∧
      swan k⸨X⸩ R = a*m ∧ swan k⸨X⸩ S = a*m := by
  letI := separable_of_modEq k a ha hmod
  have hpa : ¬ 3 ∣ a := by unfold Nat.ModEq at hmod; omega
  let hp' := Nat.prime_three.not_dvd_mul hpa hp
  let Γ := gamma m hp (critical w m) hn ξ
  have hΓ : sw Γ = m := (hr.weight_eq hw).symm.trans he
  have hpos : 0 < m := by omega
  have hβ := ord_critical w m hw he.symm hpos hp
  obtain ⟨U,V,hU,hV,c',hu,hv,ht,hsq,hb⟩ := exists_square a ha hpa _ hT h3 m hp _ hβ
  obtain ⟨J,η,ht',_,_⟩ := TamePower.adapted a ha hmod _ U V hT hU hV h3 hu hv hsq
    m hpos hp _ hβ ξ I χ had
  have hg := adapted_input (a*m) hp' c' V hV hv _ hb (normLine U hU ξ) J η ht'
  have hγ := gamma_pull a hmod U hU hu m hp _ hn ξ
  have hΓ' : sw (normLine U hU Γ) = a*m := (congrArg sw hγ).symm.trans hg
  obtain ⟨P,_,hP,_,_,_⟩ := Profile.of_parameter w hw he hm Γ hr
  have hc : critical (last m P.wild) m = critical w m := by rw [hP,critical,critical,D_last,D_last]
  have hrep : Represents (last m P.wild) Γ := by
    change Represents w Γ at hr
    rw [hP,Represents,character_last] at hr
    rwa [Represents,character_last]
  have hs : Standard (last m P.wild) := by
    intro i
    rw [last_coeff]
    split
    · simpa only [hP,last_coeff_last] using hw (Fin.last n)
    simp [Polar]
  have hw' : weight (last m P.wild) = m := (hrep.weight_eq hs).trans hΓ
  obtain ⟨i⟩ := tame_compatibility m hp hm c Γ hΓ _ hs hw' hrep a ha hmod U hU V c' hu hv
    (by rw [criticalT,hc]; exact ht) (by rwa [hc]) hΓ'
  have h₁ := basic_properties m hp c Γ hΓ
  have h₂ := basic_properties (a*m) hp' c' (normLine U hU Γ) hΓ'
  refine ⟨hΓ,U,V,hU,hV,hv,c',J,η,hΓ',hu,hb,hsq,ht',hγ,⟨i⟩,h₁.2.2.1,h₂.2.2.1,
    ?_,h₂.2.2.2.1⟩
  let R : FDRep ℂ (W k⸨X⸩) := restrict k⸨X⸩ (FieldExt k a ha) (sigma m hp c Γ hΓ)
  have hR : smooth k⸨X⸩ R := smooth_restrict k⸨X⸩ (FieldExt k a ha) _ h₁.1
  exact (swan_eq_of_iso k⸨X⸩ R (sigma (a*m) hp' c' (normLine U hU Γ) hΓ') hR h₂.1 i).trans h₂.2.2.2.1

end GL3LLC.Fourier

/-
Manuscript crosswalk for references/GL3_local.tex L1203–2485.
In Witt notation Vector k n has length n+1. At a point of degree d the
trace uses geometric Frobenius, with multiplicity d even if the point
descends. A Weil line can have an arbitrary constant Frobenius scalar.
In the stationary comparison the source coordinate is u = 1/X. A ray
line records the two germs and the closed-point scalars subject to
principal idèle reciprocity. This replaces the auxiliary global polar
Witt presentation for general p in L1453–1489. The compact cohomology
and local cycles still enter through the stated geometric inputs.

L1235 | variant | GL3LLC.WittDifferential.truncatedD_apply, GL3LLC.WittDifferential.truncatedD_add, GL3LLC.WittPolar.polar_decomposition, GL3LLC.WittPolar.quadratic_unit, GL3LLC.Fourier.laurentPsi_exp, GL3LLC.WittPolar.character_last | L1230 for all lengths and any derivation. Choose length Swan+1 by separation and counting, with exact leading pole for positive Swan. For any representative and 3r>N a principal square root inverts the truncated exponential and gives the signed residue.
L1275 | variant | GL3LLC.LaurentEmbedding.Extension.matrix_ratio, GL3LLC.LaurentEmbedding.Extension.matrix_beta, GL3LLC.LaurentEmbedding.Frame.connection_residue, GL3LLC.LaurentEmbedding.Extension.adapted_change, GL3LLC.AutomorphicCubic.adapted_transfer | L1293 gives both Iwahori depths. L1305 uses one finite-rank boundary trace for both separability cases. At depth floor(m/2)+1 the changes βT/U and ξχ_(βT/U−β) preserve the same subgroup and inducing line in both parities, without separability.
L1358 | variant | GL3LLC.Fourier.exists_tame_uniformizer, GL3LLC.Fourier.gamma, GL3LLC.Fourier.sigma, GL3LLC.Fourier.Q_geometric, GL3LLC.Fourier.gamma_swan, GL3LLC.Fourier.tame_induction, GL3LLC.Fourier.fourier_basic_properties, GL3LLC.Fourier.basic_properties | L1352 uses b=cu^(3−m) and inverse Gaussian twist. Tame induction for any positive coprime Swan uses admissibility, norm obstruction and conductor exponents. The induced inertia action is irreducible. Local Fourier equivalence and the single break give the rank-three output of Swan m irreducible on wild inertia.
L1373 | proved | GL3LLC.WittPolar.residual, GL3LLC.LaurentEmbedding.Extension.critical_adapted, GL3LLC.Fourier.critical_parameter | Same inducing line, b, Γ and parameter. The last Witt correction has differential −β_c dlog t_c. Leading terms give derivative and different of order w+2 and Swan m−w with 1≤w<m, or vanishing derivative and a tame character.
L1445 | proved | GL3LLC.Fourier.Invariants.D, GL3LLC.Fourier.Invariants.Phi, GL3LLC.Fourier.Invariants.E, GL3LLC.Fourier.inertiaFixed_det, GL3LLC.Fourier.Invariants.multiplicativity | L1435 has all three signs and factors, including negative Frobenius on inertia invariants. Arbitrary short exact sequences give unique multiplicative extensions to the virtual group.
L1490 | variant | GL3LLC.Fourier.RayLine.extend, GL3LLC.Fourier.RayLine.germs, GL3LLC.Fourier.RayLine.pointCycle_exists, GL3LLC.Fourier.RayLine.point_trace, GL3LLC.Fourier.RayLine.principalFactor_val, GL3LLC.Fourier.RayLine.normalized_trace, GL3LLC.Fourier.cycleEquiv | In u the origin is χ and the opposite germ is tame. Principal idèles and descent of the conjugate product give χ(t)^d χ(Norm(−x))/χ_d(1−xt) for every extension and x. Constant-term-one cycles retain the leading coefficient even with repeated points.
L1548 | variant | GL3LLC.Fourier.LinearFamily.cohomology, GL3LLC.Fourier.RayLine.minus_one, GL3LLC.Fourier.Stationary.linear_stalk | Full torus action after separating a constant twist by Laumon §2.5.5, rank Swan+1, tame at zero and full local transform with tame determinant at infinity. L1550 follows independently for the compact stalk by stationary phase and for any tame ray line by the principal polynomial u+1.
L1580 | variant | GL3LLC.Fourier.PolynomialStalk.linear, GL3LLC.Fourier.numerical_line, GL3LLC.Fourier.Stationary.line_identity, GL3LLC.Fourier.Stationary.uniformizer_change | Every rank-one character including unramified. A finite jet sum with t^conductor computes the local constant directly, bypassing the choice of a leading additive coefficient. L1583 holds for any order-one substitution with factor χ(v′).
L1659 | variant | GL3LLC.Fourier.PolynomialStalk.polynomial, GL3LLC.Fourier.PolynomialStalk.ratio, GL3LLC.FourierNewton.polynomial_sum, GL3LLC.FourierNewton.G_ne_zero, GL3LLC.Fourier.Stationary.linear_stalk | L1661 and L1683 for n=N+1 prime to p. The tuple bijection separates the common Newton sum and the linear determinant at −1. The scalar is (−1)^N G χ(n a_n t^N) and is nonzero.
L1758 | variant | GL3LLC.Fourier.Stationary.Place.rank_difference, GL3LLC.Fourier.Stationary.stationary_ratio, GL3LLC.Fourier.Stationary.polynomial_fourier, GL3LLC.Fourier.Stationary.formal_fourier | Any positive order and nonzero derivative, including wild ramification. Power traces of the generic and special stalks count derivative multiplicities branch by branch even over coincident critical values. Frobenius and the principal unit are compared separately. Hensel approximation and the chain rule yield the stated derivative factor.
L1806 | variant | GL3LLC.Fourier.Stationary.total_compatibility, GL3LLC.Fourier.Stationary.Residue.compatibility, GL3LLC.Fourier.Stationary.induction_compatibility | L1808 for any finite separable extension. Split into totally ramified and constant steps. Cyclic Frobenius blocks and dimension-zero epsilon induction cancel the constant-step factors for equal ranks.
L1853 | variant | GL3LLC.Fourier.Stationary.finite_identity, GL3LLC.Fourier.Stationary.determinant_epsilon, GL3LLC.Fourier.determinant_epsilon | All smooth irreducibles of dimension n>1. Dimension-zero Brauer induction on a finite quotient, restoration of the unramified twist and scaling to dt/t give the exact sign, q-power and determinant. The independent argument uses Deligne in place of Langlands and Ueda. The original route via Laumon §3.5.1.1 remains available.
L1873 | proved | GL3LLC.AffineEtale.detect, GL3LLC.AffineEtale.reductions_detect | Arbitrary finite field. Chebotarev on a nonempty principal open suffices since every nonempty open contains one. Detection includes Hausdorff characters and compatible reductions.
L1882 | proved | GL3LLC.Fourier.RelativeBasis.tame_section, GL3LLC.Fourier.symbol_norm, GL3LLC.Fourier.Geometry.DetLine.symbol, GL3LLC.Fourier.RelativeBasis.compatible_evaluation | Work in the formal parameter along the section. A common even degree prime to three and v^n=−z give the sign Norm(v)=z. Uniqueness on finite points gives compatibility at every precision. The point formula pulls back to affine domains.
L1893 | proved | GL3LLC.Fourier.RelativeBasis.evaluation_hom, GL3LLC.Fourier.RelativeBasis.compatible_evaluation, GL3LLC.Fourier.RelativeBasis.evaluate_weil, GL3LLC.Fourier.RelativeBasis.value_jet | Corestriction for the same three finite substitutions, integer valuation including negative powers, multiplicativity, all finite constant extensions and approximation by jets. Compatible reductions are prime-independent. For the comparison at ℓ=2 the constant Weil scalar is restored explicitly.
L1936 | variant | GL3LLC.Fourier.exists_deformation, GL3LLC.Fourier.Deformation.open_nonempty, GL3LLC.WittPolar.relative_residual, GL3LLC.WittPolar.deformed_characters, GL3LLC.LaurentEmbedding.Extension.deformed_type, GL3LLC.LaurentEmbedding.Extension.deformed_type_zero, GL3LLC.Fourier.deformed_induction_all_lengths, GL3LLC.Fourier.stationaryLine_eq | L1951 holds over the full relative ring. All fibers are adapted and the origin recovers the same line. On the open, different 3, Swan m−1, L1938 at floor(m/2) and L1943 hold. Shift one Witt place for the Legendre calculation, then remove the auxiliary constant twist and identify the Kummer product with the discriminant pullback.
L1983 | variant | GL3LLC.Fourier.constant_family, GL3LLC.Fourier.Geometry.determinant_families, GL3LLC.Fourier.Geometry.first_stationary, GL3LLC.Fourier.Geometry.second_family, GL3LLC.Fourier.Geometry.second_output_spec, GL3LLC.Fourier.Geometry.reduce_preserves_swan, GL3LLC.Fourier.Geometry.CoefficientStalk.first_relative, GL3LLC.Fourier.Geometry.CoefficientStalk.second_relative | Ranks 3 and S+3, Swan m and S=max(m,3d), determinant bound floor(m/3) and tame second determinant. L2017 and L2030 use monomial direct image, reciprocal target and Q⁻¹ applied before the second transform. Germ traces on all powers determine determinants. At ℓ=2 the stalks on affine base changes are free in degree one and commute with all finite algebra changes by splitting the adjacent differentials.
L2066 | variant | GL3LLC.Fourier.unified_large_conductor_comparison, GL3LLC.Fourier.Deformation.match_by_evaluation, GL3LLC.Fourier.Deformation.match_of_reductions, GL3LLC.Fourier.automorphic_family, GL3LLC.Fourier.gauss_family | The comparison holds before critical normalization for every m>3 prime to three. The manuscript's two determinant lines are available. The main route specializes the second symbol at each precision and recovers the determinant from the weighted twisted factors.
L2127 | variant | GL3LLC.Fourier.Component.open_composite, GL3LLC.Fourier.Component.open_disjoint, GL3LLC.Fourier.Component.composite, GL3LLC.Fourier.Component.affine_clean, GL3LLC.Fourier.Component.affine_dimension, GL3LLC.Fourier.Component.split_family | L2129 at the level of any pair of open adjunctions with smooth base change, and concretely on Fourier charts. For every positive degree prime to three, duality with −P and the Euler characteristic prove bijectivity and dimension deg P−1. Pairwise disjoint components split as a finite sum.
L2149 | variant | GL3LLC.Fourier.quartic_component_maps, GL3LLC.Fourier.Quartic.centering, GL3LLC.Fourier.Quartic.center_order, GL3LLC.Fourier.Quartic.scale_order, GL3LLC.Fourier.Quartic.OnSource.blowup_source | For both m, take degree one in the common finite chart. It gives the smooth component, orders 2m/9 and m/4, L2157, both bijections and equivariant compact cohomology with the inverse Gaussian restored. The proof treats both conductors together and controls all translates.
L2208 | proved | GL3LLC.Fourier.Component.equivariant, GL3LLC.Fourier.Component.intertwining, GL3LLC.Fourier.Component.comparison | The commuting diagram for arbitrary representations gives equivariance. The chart proof checks the normalized torsor translations and the common tame factor for every Weil element.
L2238 | variant | GL3LLC.Fourier.exists_tame_adapted, GL3LLC.Fourier.TamePower.exists_square, GL3LLC.Fourier.TamePower.gamma_pull, GL3LLC.Fourier.tame_compatibility, GL3LLC.Fourier.normalized_tame_cover | All positive a≡1 mod 3, arbitrary normalized length, including inseparable cubics. Field and ramification indices, adapted norm pullback, actual restriction isomorphism, ranks three and Swan am. Adaptedness uses a norm remainder and trace. Disjoint translates force stability and the unique sheet through one controls descent.
L2390 | proved | GL3LLC.CubicInductionConstant.odd_closure, GL3LLC.OddGroupDual.not_equiv_dual, GL3LLC.OddGroupPairs.eval_perm | Any separable extension with odd normal-closure degree. Squaring and the trace of interchange exclude nontrivial self-dual irreducibles. Pairing the constituents gives trivial determinant and induction constant.
L2412 | proved | GL3LLC.Fourier.matrix_transfer, GL3LLC.Fourier.TamePower.trace_psi, GL3LLC.Fourier.TamePower.norm_parameter | For every twist and a≡1 mod 3, the central quotient has fourth power one and equals one for a≡1 mod 4. Includes the sign of Norm(ϖ₄), the trace additive character and the parity check at thirteen. The result also applies for larger m prime to three.
L2426 | variant | GL3LLC.Fourier.equal_characteristic_comparison, GL3LLC.Fourier.tame_descent, GL3LLC.Fourier.TamePower.exists_odd_galois, GL3LLC.Fourier.TamePower.odd_closure_thirteen, GL3LLC.CubicInductionConstant.odd_closure, GL3LLC.Fourier.realizes_exists, GL3LLC.Fourier.coordinate_comparison | All adapted data by Laurent coordinates. Rank three, irreducibility, scalar determinant, every twist, additive character and complex argument, both L-factors one. For L2456 the splitting field has no involution by the action on thirteenth roots. Descent uses degrees 4 and 13 and coprime exponents 16 and 13.
-/

