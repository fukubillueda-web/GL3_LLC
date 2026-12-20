import GL3LLC.FourierCommonChart

/-!
# Finite definition of the quartic chart above the target field

Work first on the upper source, then use its degree-three structure
over the target. No separation assumption on that cubic extension
is required. Both source coefficients and the target uniformizer
are transported through the specified Laurent substitutions.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Quartic
open WittPolar LaurentEmbedding TamePower HahnSeries
noncomputable section


variable {k : Type} [Field k] [Finite k] [CharP k 3] {m : ℕ}
  {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

def scalar (L : Type) [Field L] [Algebra k⸨X⸩ L] (d : k) :=
  algebraMap k⸨X⸩ L (C d : k⸨X⸩)

def target (k L : Type) [Field k] [Field L] [Algebra k⸨X⸩ L] :=
  algebraMap k⸨X⸩ L (parameterUnit k : k⸨X⸩)

def OnSource (P : Profile k m) (a : ℕ) (c : kˣ) (L : Type) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L]
    (u : L) (D : ChartData L) : Prop :=
  0 < ord L u ∧ u ≠ 0 ∧ 0 < ord L D.x ∧ 0 < ord L D.s ∧ D.s ≠ 0 ∧
  (9:ℕ) • ord L D.x = (2*m : ℕ) • ord L u ∧
  (4:ℕ) • ord L D.s = m • ord L u ∧
  CommonChart m a (scalar L (P.A:k)) (scalar L P.d) (scalar L (c:k))
    (target k L ^ a) u D

private theorem positive_center {u x s : L} (a m : ℕ) (ha : 0 < a) (hm : 0 < m)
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
theorem Profile.finite_chart :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra k⸨X⸩ L) (_ : ValuativeExtension k⸨X⸩ L)
      (_ : Module.Finite k⸨X⸩ L) (_ : CharP L 3) (u : L) (D : ChartData L),
      OnSource P a c L u D := by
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
  obtain ⟨L,f,v,t,l,e,y,fin,gal,p,D,h⟩ :=
    @reduce_both E _ _ _ ie ip (a*m) m n (Nat.mul_pos ha P.positive) A d hm hA hd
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
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := positive_center _ _ hp P.positive hval h.1 h.2.1
  refine ⟨L,f,v,t,l,al,va,fi,p,u,D,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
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
  rwa [← han] at hc

end
end GL3LLC.Fourier.Quartic
