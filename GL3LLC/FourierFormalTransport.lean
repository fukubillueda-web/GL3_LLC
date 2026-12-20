import GL3LLC.FourierChange
import GL3LLC.FourierExactInvariants
import GL3LLC.FourierPolynomialApprox
import GL3LLC.LaurentEmbeddingUnique

/-!
# Transport of induced lines under a change of Laurent coordinate

The chosen identifications of algebraic closures need not compose in a
tower. On a smooth representation, their discrepancy can be represented
by a single Weil element. Translating the inducing line by this element
gives the intertwiner in degree one at the top of the tower.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil MonomialInduction CategoryTheory LaurentEmbedding LaurentEmbedding.Extension
open scoped Classical GL3LLC.LocalWeil GL3LLC.CubicNormalOverfield

noncomputable section

section Closure

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

private theorem commutes_root (g : W F) (z : AlgebraicClosure F) (hz : unramifiedRoot F z) :
    g.val (σ z) = σ (g.val z) := by
  have hg : g ∈ Subgroup.closure (frobeniusLifts F) := by
    rw [closure_frobeniusLifts]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction generalizing z with
  | mem g hg =>
    have ht : unramifiedRoot F (σ z) := by
      obtain ⟨n, hn, h⟩ := hz
      exact ⟨n, hn, by rw [← map_pow, h, map_one]⟩
    rw [hg _ ht, hg _ hz, map_pow]
  | one => rfl
  | mul a b _ _ ha hb =>
    change a.val (b.val (σ z)) = σ (a.val (b.val z))
    rw [hb z hz, ha _ (root_apply F b hz)]
  | inv a _ ha =>
    apply a.val.injective
    change a.val (a.val.symm (σ z)) = a.val (σ ((a⁻¹ : W F).val z))
    rw [ha _ (root_apply F a⁻¹ hz)]
    exact (a.val.apply_symm_apply _).trans (congrArg σ (a.val.apply_symm_apply z).symm)

open IntermediateField in
/-- One Weil element agrees with the closure automorphism on every
conjugate of every element of a prescribed finite set. -/
private theorem weil_approx (S : Finset (AlgebraicClosure F)) :
    ∃ w : W F, ∀ z ∈ S, ∀ g : W F, w.val (g.val z) = σ (g.val z) := by
  let K := separableClosure F (AlgebraicClosure F)
  let q := ringExpChar F
  letI : ExpChar (AlgebraicClosure F) q := by
    have heq : q = ringExpChar (AlgebraicClosure F) := by
      unfold q ringExpChar
      rw [Algebra.ringChar_eq F (AlgebraicClosure F)]
    rw [heq]
    exact ringExpChar.expChar _
  choose n y hy using fun z : S => IsPurelyInseparable.pow_mem K q z.val
  let E := IntermediateField.adjoin F (Set.range y)
  letI : Module.Finite F E := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let L := normalClosure F E K
  let j : L →ₐ[F] AlgebraicClosure F := K.val.comp L.val
  letI := j.toAlgebra
  letI : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨w, hw⟩ := projection_surjective F L j (σ.restrictNormal L)
  have h (x : L) : w.val (j x) = σ (j x) := by
    rw [← projection_apply F L j, hw]
    exact σ.restrictNormal_commutes L x
  refine ⟨w, fun z hz g => ?_⟩
  let i : S := ⟨z, hz⟩
  let t : L := ⟨y i, E.le_normalClosure (subset_adjoin F _ (Set.mem_range_self i))⟩
  have ht : j t = z ^ q ^ n i := hy i
  apply iterateFrobenius_inj (AlgebraicClosure F) q (n i)
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← map_pow, ← map_pow,
    ← ht, ← projection_apply F L j]
  exact h _

private theorem smooth_transport (V : FDRep ℂ (W F)) (hs : smooth F V) :
    ∃ w : W F, ∀ g b : W F, (∀ z, b.val (σ z) = σ (g.val z)) →
      V.ρ (w * g) = V.ρ (b * w) := by
  obtain ⟨S, hS⟩ := hs
  obtain ⟨w, hw⟩ := weil_approx F σ S
  refine ⟨w, fun g b hb => ?_⟩
  have hfix (z : AlgebraicClosure F) (h : w.val (g.val z) = b.val (w.val z)) :
      ((b * w)⁻¹ * (w * g) : W F).val z = z :=
    (b * w : W F).val.symm_apply_eq.mpr h
  have h := hS ((b * w)⁻¹ * (w * g)) (by
    constructor
    · intro z hz
      apply hfix
      have hc := (commutes_root F σ b z hz).symm.trans (hb z)
      rw [commutes_root F w.val b z hz, σ.injective hc]
    · intro z hz
      apply hfix
      rw [hw z hz g, show w.val z = σ z from hw z hz 1, hb])
  rw [← mul_inv_cancel_left (b * w) (w * g), map_mul, h, mul_one]

end Closure

/-- Translation of the base line determines an isomorphism once the
stabilizer actions agree and the two indices are equal. -/
private theorem frame_iso {G H K X Y : Type} [Group G] [Group H] [Group K]
    [Fintype X] [Fintype Y] [MulAction G X] [MulAction G Y]
    (D : Frame G H X) (B : Frame G K Y) (χ : H →* ℂˣ) (μ : K →* ℂˣ)
    (hd : Module.finrank ℂ (D.rep χ) = Module.finrank ℂ (B.rep μ))
    (ι : H →* K) (hχ : ∀ h, χ h = μ (ι h)) (w : G)
    (hw : ∀ h, (B.rep μ).ρ (w * D.i h) = (B.rep μ).ρ (B.i (ι h) * w)) :
    Nonempty (D.rep χ ≅ B.rep μ) := by
  let V := B.rep μ
  let v := V.ρ w⁻¹ (B.basis μ B.x)
  have hv (h : H) : V.ρ (D.i h) v = (χ h : ℂ) • v := by
    have he : V.ρ (w * D.i h) = V.ρ (B.i (ι h) * w) := hw h
    change V.ρ (D.i h) (V.ρ w⁻¹ _) = _
    rw [← Module.End.mul_apply, ← map_mul,
      show D.i h * w⁻¹ = w⁻¹ * (w * D.i h) * w⁻¹ by group,
      map_mul, map_mul, he, ← map_mul, ← map_mul,
      show w⁻¹ * (B.i (ι h) * w) * w⁻¹ = w⁻¹ * B.i (ι h) by group,
      map_mul, Module.End.mul_apply]
    unfold V
    rw [B.rep_basis, B.i_smul_x, B.cocycle_i_x, map_smul, hχ]
  let f : D.rep χ →ₗ[ℂ] V := (D.basis χ).constr ℂ fun x => V.ρ (D.s x) v
  have hf (x : X) : f (D.basis χ x) = V.ρ (D.s x) v := (D.basis χ).constr_basis ℂ _ x
  have he (g : G) : f.comp ((D.rep χ).ρ g) = (V.ρ g).comp f := by
    apply (D.basis χ).ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, D.rep_basis, map_smul, hf, hf,
      ← Module.End.mul_apply (V.ρ g), ← map_mul, ← D.s_mul_i_cocycle, map_mul,
      Module.End.mul_apply, hv, map_smul]
  have hs : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (B.basis μ).span_eq, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    refine ⟨(D.rep χ).ρ (B.s y * w) (D.basis χ D.x), ?_⟩
    rw [← LinearMap.comp_apply, he, LinearMap.comp_apply, hf, D.hs0, map_one,
      Module.End.one_apply]
    unfold v
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]
    simp [V, B.hs]
  let e := LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  exact he g

section Tower

variable (F K E : Type) [Field F] [Field K] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F K] [ValuativeExtension F K] [Module.Finite F K] [Algebra.IsSeparable F K]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  [Algebra K E] [ValuativeExtension K E] [Module.Finite K E] [Algebra.IsSeparable K E]
  [IsScalarTower F K E]

/-- Changing the top field by a degree-one extension preserves induction.
The algebra maps form a tower, with no compatibility assumed of the
separately chosen identifications of algebraic closures. -/
theorem induced_tower_one (hd : Module.finrank K E = 1) (χ : ContinuousQuasiChar E) :
    Nonempty (induced F E χ ≅ induced F K (pullLine K E χ)) := by
  let η := pullLine K E χ
  letI : IsScalarTower F K (AlgebraicClosure E) :=
    IsScalarTower.to₁₂₄ F K E (AlgebraicClosure E)
  let σ := (closureEquiv F E).symm.trans
    (((closureEquiv K E).restrictScalars F).trans (closureEquiv F K))
  obtain ⟨w, hw⟩ := smooth_transport F σ _ (smooth_induced F K η)
  refine frame_iso (frame F E) (frame F K) (lift E χ) (lift K η)
    ?_ (inclusion K E) ?_ w ?_
  · change Module.finrank ℂ (induced F E χ) = Module.finrank ℂ (induced F K η)
    rw [induced_finrank, induced_finrank, ← Module.finrank_mul_finrank F K E, hd, mul_one]
  · intro h
    rw [lift_apply, lift_apply, recMap_inclusion]
    apply congrArg χ
    apply Units.ext
    obtain ⟨x, hx⟩ := (Module.Free.bijective_algebraMap_of_finrank_eq_one hd).2
      (recMap E h : E)
    change (recMap E h : E) = algebraMap K E (Algebra.norm K (recMap E h : E))
    rw [← hx, Algebra.norm_algebraMap, hd, pow_one]
  · intro h
    apply hw
    intro z
    obtain ⟨x, rfl⟩ := (closureEquiv F E).surjective z
    have he (u : AlgebraicClosure E) :
        σ (closureEquiv F E u) = closureEquiv F K (closureEquiv K E u) := by
      change closureEquiv F K (closureEquiv K E ((closureEquiv F E).symm _)) = _
      rw [AlgEquiv.symm_apply_apply]
    change (inclusion F K (inclusion K E h)).val (σ _) =
      σ ((inclusion F E h).val _)
    rw [inclusion_apply F E, he, he, inclusion_apply F K, inclusion_apply K E]

end Tower

variable {k : Type} [Field k] [Finite k]
  {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
  (T : k⸨X⸩) (hT : 0 < T.order) (hd : LaurentSeries.derivative k T ≠ 0)
  (S : k⸨X⸩) (hS : 0 < S.order) (hdS : LaurentSeries.derivative k S ≠ 0)
  (v : k⸨X⸩) (hv : 0 < v.order) (h1 : v.order = 1) (he : embed v hv S = T)

/-- The smooth induced Weil object for the specified Laurent embedding. -/
def substitutionObject (hd : LaurentSeries.derivative k T ≠ 0)
    (χ : LocalQuasiCharData k⸨X⸩) : WeilObject k⸨X⸩ :=
  letI := (separable_iff T hT).mpr hd
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  Invariants.ind k (Extension T hT) ξ.character

include he in
omit [Finite k] in
private theorem embed_tower (x : k⸨X⸩) :
    embed T hT x = embed v hv (embed S hS x) := by
  symm
  apply eq_embed T hT ((embed v hv).toRingHom.comp (embed S hS).toRingHom)
  · intro c
    change embed v hv (embed S hS (HahnSeries.C c)) = _
    rw [embed_C, embed_C]
  · change embed v hv (embed S hS (HahnSeries.single 1 1)) = _
    rw [embed_X, he]
  · intro y
    change (embed v hv (embed S hS y)).order = _
    rw [embed_order, embed_order, ← he, embed_order, mul_assoc]

include h1 he in
/-- The induction in the coordinate v agrees with the original induced
representation whenever substituting v in S recovers T. -/
theorem substitutionObject_coordinate (χ : LocalQuasiCharData k⸨X⸩) :
    Nonempty ((substitutionObject T hT hd χ).val ≅
      (substitutionObject S hS hdS (coordinate v hv χ)).val) := by
  letI := (separable_iff T hT).mpr hd
  letI := (separable_iff S hS).mpr hdS
  letI : Algebra (Extension S hS) (Extension T hT) := Extension.algebra v hv
  letI : ValuativeExtension (Extension S hS) (Extension T hT) := extendsValuation v hv
  letI : Module.Finite (Extension S hS) (Extension T hT) := Extension.finite v hv
  letI : Algebra.IsSeparable (Extension S hS) (Extension T hT) :=
    (separable_iff v hv).mpr (uniformizer_derivative v hv h1)
  letI : IsScalarTower k⸨X⸩ (Extension S hS) (Extension T hT) :=
    IsScalarTower.of_algebraMap_eq (embed_tower T hT S hS v hv he)
  have hdeg : Module.finrank (Extension S hS) (Extension T hT) = 1 := by
    exact (degree v hv).trans (by rw [h1]; rfl)
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  exact induced_tower_one k⸨X⸩ (Extension S hS) (Extension T hT) hdeg ξ.character

include hψ in
theorem substitutionD_object (χ : LocalQuasiCharData k⸨X⸩) :
    substitutionD ψ T hT hd χ = (Invariants.D ψ (substitutionObject T hT hd χ) : ℂ) := by
  letI := (separable_iff T hT).mpr hd
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  exact (Invariants.D_induced ψ hψ (Extension T hT) ξ.character).symm

include hψ h1 he in
/-- Pass the coordinate isomorphism through the exact determinant
invariant on the Grothendieck group. -/
theorem substitutionD_coordinate (χ : LocalQuasiCharData k⸨X⸩) :
    substitutionD ψ T hT hd χ =
      substitutionD ψ S hS hdS (coordinate v hv χ) := by
  obtain ⟨i⟩ := substitutionObject_coordinate T hT hd S hS hdS v hv h1 he χ
  rw [substitutionD_object ψ hψ, substitutionD_object ψ hψ]
  rw [← virtualLift_class (Invariants.D ψ) (Invariants.D_exact ψ hψ),
    ← virtualLift_class (Invariants.D ψ) (Invariants.D_exact ψ hψ),
    virtualClass_iso i]

local notation "X₀" => (HahnSeries.single 1 1 : k⸨X⸩)

include hψ in
/-- One polynomial and one uniformizer work simultaneously for all
inducing characters. The differential is in the original coordinate. -/
theorem substitutionD_polynomial_approx :
    ∃ (v : k⸨X⸩) (P : k[X]) (hv : 0 < v.order)
      (hP : 0 < (Polynomial.aeval X₀ P).order)
      (hdP : LaurentSeries.derivative k (Polynomial.aeval X₀ P) ≠ 0),
      v.order = 1 ∧ 1 < (v - X₀).orderTop ∧
      P.coeff 0 = 0 ∧ ¬ p ∣ P.natDegree ∧ Polynomial.aeval v P = T ∧
      LaurentSeries.derivative k T =
        Polynomial.aeval v (Polynomial.derivative P) * LaurentSeries.derivative k v ∧
      ∀ χ : LocalQuasiCharData k⸨X⸩, substitutionD ψ T hT hd χ =
        substitutionD ψ (Polynomial.aeval X₀ P) hP hdP (coordinate v hv χ) := by
  obtain ⟨v, P, h1, hclose, h0, hp, hval, hder⟩ := polynomial_approx k p T hT hd
  have hv : 0 < v.order := by rw [h1]; decide
  have he : embed v hv (Polynomial.aeval X₀ P) = T := by
    rw [← Polynomial.aeval_algHom_apply, embed_X, hval]
  have hP : 0 < (Polynomial.aeval X₀ P).order := by
    rwa [← he, embed_order, h1, one_mul] at hT
  have hdP : LaurentSeries.derivative k (Polynomial.aeval X₀ P) ≠ 0 := by
    intro hz
    apply hd
    rw [← he, derivative_embed, hz, map_zero, zero_mul]
  exact ⟨v, P, hv, hP, hdP, h1, hclose, h0, hp, hval, hder,
    substitutionD_coordinate ψ hψ T hT hd _ hP hdP v hv h1 he⟩

end
end GL3LLC.Fourier
