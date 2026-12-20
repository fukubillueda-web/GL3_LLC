import GL3LLC.FourierSmallRestriction
import GL3LLC.FourierTameSquare
import GL3LLC.FourierTameNormalization

/-!
# One chart for the quartic phase and both component maps

Proposition 12.2 uses the same center and fourth root for the arithmetic
phase and for the blowup carrying the two geometric maps. Keep them as
part of the witness throughout the tower of finite extensions.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Quartic
open WittPolar LaurentEmbedding TamePower HahnSeries
noncomputable section

variable {T : Type} [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]

/-- The coefficients in the two rows of the phase expansion. The inputs
`g` and `d` are the polar terms evaluated at the critical point. -/
def Centered (m : ℕ) (g d : T) (D : ChartData T) : Prop :=
  let A := if m = 1 then g else -g + d
  let J := -(g + d)
  IsCenter A J d D.x ∧ A * D.s ^ 4 = 1 ∧
  ∀ z : T, phase A J d (D.x + z) =
    phase A J d D.x + A * z ^ 4 + d * z ^ 2 + (q A d D.x * z) ^ 3 - q A d D.x * z

variable [CharP T 3]

omit [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T] in
/-- Characterize the polynomial by an identity with a remainder divisible
by the fifth power and with denominator a unit at zero. -/
theorem polar_expansion (m : ℕ) (g d : T) (hm : (m = 1 ∧ d = 0) ∨ m = 2) :
    let A := if m = 1 then g else -g + d
    let J := -(g + d)
    let μ := if m = 1 then -g else -d
    ∀ x : T, 1 + x ≠ 0 →
      g / (1+x)^m + d / (1+x) + (-g+d) * (1+x)^(3-m) =
        -d + phase A J d x + remainder μ (-A) x := by
  rcases hm with ⟨rfl,rfl⟩ | rfl
  · intro A J μ x hx
    have h := phase_one (-g) x hx
    simp only [neg_neg] at h
    simp only [A, J, μ, if_true, pow_one, zero_div, add_zero, neg_zero,
      zero_add, Nat.reduceSub, phase, remainder, h]
    field_simp
    ring
  intro A J μ x hx
  simp only [A, J, μ, Nat.reduceEqDiff, if_false, Nat.reduceSub, pow_one,
    phase_two g d x hx, phase, remainder]
  ring

private theorem reduce_centered (M m n : ℕ) (hM : 0 < M) (A d : T)
    (hm : (m = 1 ∧ d = 0) ∨ m = 2)
    (hA : ord T A = ↑(-(M : ℤ))) (hd : ↑(-(M : ℤ)) ≤ (2:ℕ) • ord T d) :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra T L) (_ : ValuativeExtension T L)
      (_ : Module.Finite T L) (_ : IsGalois T L) (_ : CharP L 3) (D : ChartData L),
      Reduced (ramificationIndex T L * M) m n (algebraMap T L A) (algebraMap T L d) D ∧
      Centered m (algebraMap T L A) (algebraMap T L d) D := by
  have hpos (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [Algebra T L] [ValuativeExtension T L]
      [Module.Finite T L] := Nat.mul_pos (ramificationIndex_pos T L) hM
  have hord (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [Algebra T L] [ValuativeExtension T L]
      [Module.Finite T L] :
      ord L (algebraMap T L A) = ↑(-((ramificationIndex T L * M : ℕ) : ℤ)) := by
    rw [ord_algebraMap,hA,← WithTop.coe_nsmul,nsmul_eq_mul,Nat.cast_mul,mul_neg]
  rcases hm with ⟨rfl,rfl⟩ | rfl
  · obtain ⟨L,f,v,t,l,e,y,fin,gal,p,x,s,r,w,h⟩ :=
      reduction_one T M hM (-A) (by rwa [ord_neg])
    simp only [map_neg] at h
    let a := algebraMap T L A
    obtain ⟨ρ,z,hz⟩ := h.tame_one n (hpos L) (by rw [ord_neg]; exact hord L)
    let D : ChartData L := ⟨x,s,0 + phase (-(-a)) (-a) 0 x,q (-(-a)) 0 x * s,w,ρ,z⟩
    refine ⟨L,f,v,t,l,e,y,fin,gal,p,D,?_⟩
    rw [map_zero]
    refine ⟨⟨h.center_val,h.scale_val,hpos L,h.quadratic,h.solution_small,?_,?_⟩,?_⟩
    · simpa only [D, a, add_zero, zero_div] using hz
    · intro F _ _ i e' he'
      simpa only [D, a, map_zero, zero_div, add_zero, map_neg, neg_neg, pow_one,
        Nat.reduceSub] using (h.generic_one i e' he').2
    · simpa only [Centered, D, a, if_true, add_zero, neg_neg] using
        And.intro h.center (And.intro h.scale (centering h.center))
  obtain ⟨L,f,v,t,l,e,y,fin,gal,p,x,s,r,w,h⟩ := reduction_two T M hM A d hA hd
  have hd' : ↑(-((ramificationIndex T L * M : ℕ) : ℤ)) ≤
      (2:ℕ) • ord L (algebraMap T L d) := by
    rw [ord_algebraMap,smul_comm (2 : ℕ) (ramificationIndex T L)]
    have hle := nsmul_le_nsmul_right hd (ramificationIndex T L)
    rw [← WithTop.coe_nsmul,nsmul_eq_mul,mul_neg] at hle
    simpa only [Nat.cast_mul] using hle
  let a := algebraMap T L A
  let b := algebraMap T L d
  obtain ⟨ρ,z,hz⟩ := h.tame_two n (hpos L) (hord L) hd'
  let D : ChartData L := ⟨x,s,-b + phase (-a+b) (-(a+b)) b x,q (-a+b) b x * s,w,ρ,z⟩
  refine ⟨L,f,v,t,l,e,y,fin,gal,p,D,
    ⟨h.center_val,h.scale_val,hpos L,h.quadratic,h.solution_small,hz,?_⟩,?_⟩
  · intro F _ _ i e' he'
    simpa only [D, a, b, map_add, map_neg, Nat.reduceSub, pow_one] using
      (h.generic_two i e' he').2
  · exact ⟨h.center,h.scale,centering h.center⟩

variable {k : Type} [Field k] [Finite k] [CharP k 3] {m : ℕ}
  {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

private theorem chart_orders {u x s : L} (a m : ℕ) (ha : 0 < a) (hm : 0 < m)
    (hu : ord L u = ↑(a:ℤ)) (hx : (9:ℕ) • ord L x = ↑(2 * ((a*m:ℕ):ℤ)))
    (hs : (4:ℕ) • ord L s = ↑((a*m:ℕ):ℤ)) :
    0 < ord L u ∧ u ≠ 0 ∧ 0 < ord L x ∧ 0 < ord L s ∧ s ≠ 0 ∧
    (9:ℕ) • ord L x = (2*m : ℕ) • ord L u ∧ (4:ℕ) • ord L s = m • ord L u := by
  have hu' := (ord_ne_top_iff L).mp (show ord L u ≠ ⊤ by rw [hu];simp)
  have hs' : ord L s ≠ ⊤ := by
    intro h
    rw [h,show (4:ℕ) • (⊤:WithTop ℤ) = ⊤ by decide] at hs
    exact WithTop.coe_ne_top hs.symm
  refine ⟨by rw [hu];exact_mod_cast ha,hu',?_,?_,(ord_ne_top_iff L).mp hs',?_,?_⟩
  · by_contra! h
    have he := nsmul_le_nsmul_right h 9
    rw [hx,smul_zero] at he
    have hp : 0 < (2:ℤ) * ((a*m:ℕ):ℤ) := by positivity
    exact he.not_gt (by exact_mod_cast hp)
  · by_contra! h
    have he := nsmul_le_nsmul_right h 4
    rw [hs,smul_zero] at he
    exact he.not_gt (by exact_mod_cast Nat.mul_pos ha hm)
  · rw [hx,hu,← WithTop.coe_nsmul,WithTop.coe_eq_coe,nsmul_eq_mul]
    push_cast
    ring
  rw [hs,hu,← WithTop.coe_nsmul,WithTop.coe_eq_coe,nsmul_eq_mul]
  push_cast
  ring

variable (P : Profile k m) (a : ℕ) (ha : 0 < a) (hmod : a ≡ 1 [MOD 3])
  (c : kˣ) (U : k⸨X⸩) (hU : 0 < U.order) (hu : U.order = (a : ℤ))
  (V : k⸨X⸩) (hv : V.order = 3) (ht : embed U hU (P.time c) = V ^ a)

include ha hmod hu hv ht in
/-- The critical point and the normalized quartic data survive descent
from the auxiliary source to the finite extension of the target. -/
theorem Profile.finite_chart_centered :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra k⸨X⸩ L) (_ : ValuativeExtension k⸨X⸩ L)
      (_ : Module.Finite k⸨X⸩ L) (_ : CharP L 3) (u : L) (D : ChartData L),
      OnSource P a c L u D ∧
      Curve.critical m (scalar L (P.A:k)) (scalar L P.d) u ≠ 0 ∧
      Curve.time m (scalar L (P.A:k)) (scalar L P.d) (scalar L (c:k)) u = target k L ^ a ∧
      Centered m (scalar L (P.A:k) / u^m) (scalar L P.d / u) D := by
  let hV : 0 < V.order := by omega
  let E := Extension V hV
  letI ie : IsNonarchimedeanLocalField E := Extension.localField V hV
  letI ip : CharP E 3 := Extension.char V hV
  let j := Extension.identify V hV
  let n := (a - 1)/3
  have han : a = 3*n + 1 := by unfold Nat.ModEq at hmod; unfold n; omega
  let A := j (embed U hU P.leading)
  let d := j (embed U hU P.lower)
  have hm : (m = 1 ∧ d = 0) ∨ m = 2 := by
    rcases P.shape with ⟨hm,he⟩ | hm
    · exact Or.inl ⟨hm, by unfold d; rw [Profile.lower,he,map_zero,map_zero,map_zero]⟩
    exact Or.inr hm
  obtain ⟨hA,hd⟩ := P.subst_bounds U hU a hu
  obtain ⟨L,f,v,t,l,e,y,fin,gal,p,D,h,hcenter⟩ :=
    @reduce_centered E _ _ _ ie ip (a*m) m n (Nat.mul_pos ha P.positive) A d hm hA hd
  letI al : Algebra k⸨X⸩ L := ((algebraMap E L).comp (algebraMap k⸨X⸩ E)).toAlgebra
  letI : IsScalarTower k⸨X⸩ E L := IsScalarTower.of_algebraMap_eq' rfl
  letI va : ValuativeExtension k⸨X⸩ L := by
    constructor
    intro x y
    rw [IsScalarTower.algebraMap_apply k⸨X⸩ E L,IsScalarTower.algebraMap_apply k⸨X⸩ E L,
      ValuativeExtension.vle_iff_vle,ValuativeExtension.vle_iff_vle]
  letI fi : Module.Finite k⸨X⸩ L := Module.Finite.trans E L
  let i := (algebraMap E L).comp j.toRingHom
  let u := i U
  have hi (b : k) : i (C b) = scalar L b := by
    change i (C b) = i (embed V hV (C b))
    rw [embed_C]
  have hπ : i V = target k L := by
    change i V = i (embed V hV (single 1 1))
    rw [embed_X]
  have hval : ord L u = ↑((ramificationIndex E L * a : ℕ) : ℤ) := by
    change ord L (algebraMap E L (Extension.identify V hV U)) = _
    rw [ord_algebraMap,Extension.order_identify,ord_laurent (parameter_ne_zero _ hU),hu,
      ← WithTop.coe_nsmul,nsmul_eq_mul,Nat.cast_mul]
  have hp := Nat.mul_pos (ramificationIndex_pos E L) ha
  rw [← Nat.mul_assoc] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := chart_orders _ _ hp P.positive hval h.1 h.2.1
  have hβ : i (embed U hU P.beta) = Curve.critical m (scalar L (P.A:k)) (scalar L P.d) u := by
    rw [Profile.beta,map_add,map_neg,P.leading_subst,P.lower_subst,map_add,map_neg,
      map_div₀,map_div₀,map_pow,hi,hi]
    rfl
  have hb := (map_ne_zero i).mpr ((map_ne_zero (embed U hU)).mpr P.beta_ne)
  rw [hβ] at hb
  have ht' := congrArg i ht
  have hdeg : (3:ℤ) - m = ((3-m:ℕ):ℤ) := by have := P.small; omega
  rw [Profile.time,map_div₀,map_div₀,hβ,criticalB,embed_single,hdeg,zpow_natCast,
    map_mul,map_pow,hi,map_pow,hπ] at ht'
  have hred : Reduced (ramificationIndex E L * a * m) m n
      (scalar L (P.A:k) / u^m) (scalar L P.d / u) D := by
    change Reduced _ _ _ (i (embed U hU P.leading)) (i (embed U hU P.lower)) D at h
    rw [P.leading_subst,P.lower_subst,map_div₀,map_div₀,map_pow,hi,hi] at h
    exact h
  have hshape : (m = 1 ∧ scalar L P.d = 0) ∨ m = 2 := by
    rcases P.shape with ⟨hm,he⟩ | hm
    · exact Or.inl ⟨hm, by rw [← hi,he,map_zero,map_zero]⟩
    exact Or.inr hm
  have hne : target k L ^ a ≠ 0 := pow_ne_zero a
    ((map_ne_zero _).mpr (parameterUnit k).ne_zero)
  have hc := hred.common hshape h₂ hne hb ((div_eq_iff hb).mp ht')
  rw [← han] at hc
  refine ⟨L,f,v,t,l,al,va,fi,p,u,D,⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc⟩,hb,ht',?_⟩
  change Centered m (i (embed U hU P.leading)) (i (embed U hU P.lower)) D at hcenter
  rw [P.leading_subst,P.lower_subst,map_div₀,map_div₀,map_pow,hi,hi] at hcenter
  exact hcenter

end
end GL3LLC.Fourier.Quartic

namespace GL3LLC.Fourier
open LocalWeil WittPolar LaurentEmbedding TamePower Quartic Component MonomialInduction
open scoped GL3LLC.Fourier

variable {k : Type} [Field k] [Finite k] [CharP k 3]

/-- Existence and both component isomorphisms for the small parameter.
Taking a = 1 uses the original target. The same result holds after
any of the tame substitutions used in descent. The compact cohomology
carries the transport on the displayed sheet, with the Gaussian line
restored on the nearby group. -/
theorem quartic_component_maps_centered {m n : ℕ} (hp : ¬ 3 ∣ m) (hm : m = 1 ∨ m = 2)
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
      let g := scalar L (P.A:k) / u^m
      let d := scalar L P.d / u
      let A := if m = 1 then g else -g + d
      let J := -(g + d)
      critical w m = P.beta ∧ Γ = τ * asChar k P.wild ∧
      QuasiCharTrivialOnUnitFiltration k⸨X⸩ τ 1 ∧
      Curve.critical m (scalar L (P.A:k)) (scalar L P.d) u ≠ 0 ∧
      Curve.time m (scalar L (P.A:k)) (scalar L P.d) (scalar L (c:k)) u = target k L ^ a ∧
      Quartic.coordinate L h.b h.r =
        chartC L h.u₀ * (1 + (chartC L h.x₀ + chartC L h.s₀ * chartX L)) ∧
      (9:ℕ) • ord L D.x = (2*m : ℕ) • ord L u ∧ (4:ℕ) • ord L D.s = m • ord L u ∧
      IsCenter A J d D.x ∧ A * D.s ^ 4 = 1 ∧
      (∀ z : L, phase A J d (D.x + z) =
        phase A J d D.x + A * z ^ 4 + d * z ^ 2 + (q A d D.x * z) ^ 3 - q A d D.x * z) ∧
      (∀ x : L, 1 + x ≠ 0 →
        Curve.polar m (scalar L (P.A:k)) (scalar L P.d) (u * (1 + x)) +
          Curve.critical m (scalar L (P.A:k)) (scalar L P.d) u * (1+x)^(3-m) =
          -d + phase A J d x + remainder (if m = 1 then -g else -d) (-A) x) ∧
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
  obtain ⟨L,_,_,_,_,_,_,_,hL,u,D,h,hβ,hcrit,hcent⟩ :=
    P.finite_chart_centered a ha hmod c U hU hu V hv ht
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
  refine ⟨P,τ,L,_,_,_,_,_,_,_,hL,_,u,D,h,i,hc,hq,hτ,hβ,hcrit,h.coordinate_eq,
    h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,hcent.1,hcent.2.1,hcent.2.2,?_,
    h.smooth_chart,h.clean,hj,hread,
    normalize_iso k a ha hmod (raw m hp c Γ hΓ) _ ⟨e.symm⟩, ?_⟩
  · intro x hx
    rw [Curve.polar_change]
    have hshape : (m = 1 ∧ scalar L P.d / u = 0) ∨ m = 2 := by
      rcases P.shape with ⟨hm,he⟩ | hm
      · exact Or.inl ⟨hm, by rw [scalar,he,map_zero,map_zero,zero_div]⟩
      exact Or.inr hm
    exact polar_expansion m _ _ hshape x hx
  intro g
  have hg := h.invariant i τ hR hd g
  exact ⟨hg,intertwining _ τ h.frame i (lowerSheet D) hR.1 hτ h.frame_good
    h.down_fits g hg (h.down_preserves i g hg)⟩

end GL3LLC.Fourier
