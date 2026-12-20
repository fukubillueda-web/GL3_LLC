import GL3LLC.FourierDiskFrame
import GL3LLC.FourierDisjointBlowup

/-!
# Conjugate charts over a common field of definition

Both blowup ideals are compared in the same valuation ring. The
distance between the centers decides which of the two chart
computations applies, including for an inseparable field of definition.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier Polynomial
namespace GL3LLC.Fourier.Component
open WittPolar LaurentEmbedding TamePower Quartic CategoryTheory
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L]
  [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]

variable (S : Cover k) (τ : ContinuousQuasiChar k⸨X⸩)
  (D : Frame L) (i : L →ₐ[k⸨X⸩] Ω k) (A : Sheet L)

namespace Frame

def Over (D : Frame L) (i : L →ₐ[k⸨X⸩] Ω k) (g : LocalWeil.W k⸨X⸩)
    (P : ∀ (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
      [IsNonarchimedeanLocalField T], ringOfIntegers T → ringOfIntegers T →
        ringOfIntegers T → ringOfIntegers T → Prop) : Prop :=
  ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
    (_ : IsNonarchimedeanLocalField T) (_ : Algebra k⸨X⸩ T)
    (_ : ValuativeExtension k⸨X⸩ T) (_ : Module.Finite k⸨X⸩ T)
    (j : T →ₐ[k⸨X⸩] Ω k) (l l' : L →ₐ[k⸨X⸩] T) (b r b' r' : ringOfIntegers T),
    j.comp l = i ∧ j.comp l' = g.val.toAlgHom.comp i ∧
    (b : T) = l D.b ∧ (r : T) = l D.r ∧ (b' : T) = l' D.b ∧ (r' : T) = l' D.r ∧
    (r : T) ≠ 0 ∧ (r' : T) ≠ 0 ∧ ord T (r : T) = ord T (r' : T) ∧ P T b r b' r'

private theorem member {F T : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
    (j : T →ₐ[F] AlgebraicClosure F) (b r x : T) (hr : r ≠ 0) :
    j x ∈ disk F (j b) (j r) ↔ ord T r ≤ ord T (x-b) := by
  change IsIntegral (ringOfIntegers F) ((j x - j b) / j r) ↔ _
  rw [← map_sub,← map_div₀]
  refine (isIntegral_algHom_iff (j.restrictScalars (ringOfIntegers F))
    j.injective (x := (x-b)/r)).trans ?_
  letI := ringOfIntegers_isIntegralClosure F T
  have hi (z : T) : IsIntegral (ringOfIntegers F) z ↔ z ∈ ringOfIntegers T := by
    rw [IsIntegralClosure.isIntegral_iff (A := ringOfIntegers T)]
    exact ⟨by rintro ⟨y, hy⟩; rw [← hy]; exact y.property, fun hy => ⟨⟨_,hy⟩, rfl⟩⟩
  rw [hi,← ord_nonneg_iff_mem_integer,ord_div]
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff T).mpr hr)
  rw [← hn]
  by_cases h : x - b = 0
  · simp [h]
  obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff T).mpr h)
  rw [← hm,← WithTop.LinearOrderedAddCommGroup.coe_sub,← WithTop.coe_zero,
    WithTop.coe_le_coe, WithTop.coe_le_coe,sub_nonneg]

omit [CharP k 3] in
theorem common_field (h : D.good) (g : LocalWeil.W k⸨X⸩) :
    D.Over i g (fun T _ _ _ _ b r b' _ =>
      (D.Stable i g → ord T (r : T) ≤ ord T ((b : T) - b')) ∧
      (Disjoint (g.val '' D.tube i) (D.tube i) → ord T ((b : T) - b') < ord T (r : T))) := by
  letI : Module.Finite k⸨X⸩ i.fieldRange := Module.Finite.equiv
    (AlgEquiv.ofInjectiveField i).toLinearEquiv
  let K := IntermediateField.normalClosure k⸨X⸩ i.fieldRange (Ω k)
  obtain ⟨v,τ,hK,hv⟩ := BoundaryCompositum.exists_local_structure k⸨X⸩ K
  let l : L →ₐ[k⸨X⸩] K := i.codRestrict K.toSubalgebra
    (fun x => i.fieldRange.le_normalClosure ⟨x, rfl⟩)
  let σ := g.val.restrictNormal K
  have hl' : K.val.comp (σ.toAlgHom.comp l) = g.val.toAlgHom.comp i := by
    ext x
    exact g.val.restrictNormal_commutes K (l x)
  have hb (x : ringOfIntegers L) (hx : x ∈ IsLocalRing.maximalIdeal (ringOfIntegers L)) :
      0 < ord K (l x) :=
    (positive_iff k⸨X⸩ K K.val _).mp ((positive_iff k⸨X⸩ L i _).mpr
      ((ord_pos_iff_mem_maximalIdeal L x).mpr hx))
  let b : ringOfIntegers K := ⟨l D.b, (ord_nonneg_iff_mem_integer _ _).mp (hb D.b h.2.2.1).le⟩
  let r : ringOfIntegers K :=
    ⟨l D.r, (ord_nonneg_iff_mem_integer _ _).mp (hb D.r h.2.2.2.1).le⟩
  have hs (x : ringOfIntegers K) : σ x ∈ ringOfIntegers K := by
    rw [← ord_nonneg_iff_mem_integer,ord_galoisConjugate k⸨X⸩ K]
    exact (ord_nonneg_iff_mem_integer _ _).mpr x.property
  let b' : ringOfIntegers K := ⟨σ b,hs b⟩
  let r' : ringOfIntegers K := ⟨σ r,hs r⟩
  have hr : (r : K) ≠ 0 := (map_ne_zero l).mpr h.1
  have hr' : (r' : K) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hr
  have he : ord K (r : K) = ord K (r' : K) := (ord_galoisConjugate k⸨X⸩ K σ _).symm
  refine ⟨K,inferInstance,v,τ,hK,inferInstance,hv,inferInstance,K.val,l,σ.toAlgHom.comp l,b,r,b',r',rfl,hl',rfl,rfl,rfl,rfl,
    hr,hr',he,?_⟩
  have hm : K.val b ∈ D.tube i := by
    change IsIntegral (ringOfIntegers k⸨X⸩) ((i D.b - i D.b) / i D.r)
    rw [sub_self,zero_div]
    exact isIntegral_zero
  have hx : K.val b ∈ g.val '' D.tube i ↔ ord K (r : K) ≤ ord K ((b : K) - b') := by
    have hb' : K.val b' = g.val (i D.b) := DFunLike.congr_fun hl' (D.b : L)
    have hr'' : K.val r' = g.val (i D.r) := DFunLike.congr_fun hl' (D.r : L)
    rw [tube,disk_conjugate,← hb',← hr'',he]
    exact member K.val b' r' b hr'
  exact ⟨fun hg => hx.mp (hg.symm ▸ hm),fun hd => lt_of_not_ge
    (fun hle => Set.disjoint_left.mp hd (hx.mpr hle) hm)⟩

def SameChart (g : LocalWeil.W k⸨X⸩) : Prop :=
  D.Over i g (fun T _ _ _ _ b r b' r' => blowupIdeal T b r = blowupIdeal T b' r')

/-- Both affine charts persist on the common modification. They
cannot share a point on a flat local model over the valuation ring. -/
def Separate (g : LocalWeil.W k⸨X⸩) : Prop :=
  D.Over i g (fun T _ _ _ _ b r b' r' =>
    (blowupIdeal T b' r').map (Polynomial.eval₂RingHom (chartC T) (coordinate T b r)) =
      Ideal.span {chartC T (b-b')} ∧
    (blowupIdeal T b r).map (Polynomial.eval₂RingHom (chartC T) (coordinate T b' r')) =
      Ideal.span {chartC T (b'-b)} ∧
    ∀ (R S : Type) [CommRing R] [CommRing S] [Nontrivial S]
      (f : ringOfIntegers T →+* R) (π : R →+* S), IsLeftRegular (f (b-b')) →
      (∀ t : ringOfIntegers T, 0 < ord T (t : T) → π (f t) = 0) →
      ∀ x y : R, f b + f r * x ≠ f b' + f r' * y)

omit [CharP k 3] in
theorem same_chart (h : D.good) (g : LocalWeil.W k⸨X⸩) (hg : D.Stable i g) :
    D.SameChart i g := by
  obtain ⟨T,ft,v,t,hT,al,hv,fin,j,l,l',b,r,b',r',hj,hj',hb,hr,hb',hr',hn,hn',he,hs,_⟩ :=
    D.common_field i h g
  exact ⟨T,ft,v,t,hT,al,hv,fin,j,l,l',b,r,b',r',hj,hj',hb,hr,hb',hr',hn,hn',he,
    blowupIdeal_eq T b b' r r' he (hs hg)⟩

omit [CharP k 3] in
theorem separate (h : D.good) (g : LocalWeil.W k⸨X⸩)
    (hg : Disjoint (g.val '' D.tube i) (D.tube i)) :
    D.Separate i g := by
  obtain ⟨T,ft,v,t,hT,al,hv,fin,j,l,l',b,r,b',r',hj,hj',hb,hr,hb',hr',hn,hn',he,_,hs⟩ :=
    D.common_field i h g
  have hlt := hs hg
  have hlt' : ord T ((b' : T) - b) < ord T (r' : T) := by
    rwa [← neg_sub (b : T) (b' : T), ord_neg, ← he]
  exact ⟨T,ft,v,t,hT,al,hv,fin,j,l,l',b,r,b',r',hj,hj',hb,hr,hb',hr',hn,hn',he,
    disjoint_chart_map T b b' r r' he hlt,disjoint_chart_map T b' b r' r he.symm hlt',
    fun _ _ _ _ _ => no_common_chart T b b' r r' he hlt⟩

end Frame

end
end GL3LLC.Fourier.Component
