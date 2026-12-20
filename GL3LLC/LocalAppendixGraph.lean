import GL3LLC.LocalSupercuspidal
import GL3LLC.ManuscriptGlobalAudit

/-!
# The rank-three classes on the common Deligne graph

The pullback of the Weil quotient isomorphism used in the appendix acts on
all ranks at once. We restrict that graph to the irreducible representations
of dimension three, then identify the two actual parameters in the comparison.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields

open LocalWeil RankThree CategoryTheory

noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} {C : Proximity F L n}
  {R : Subgroup (W F × W L)}

namespace WeilTransport

/-- The data on a single graph in the all-rank Deligne theorem. -/
def DeligneGraph (C : Proximity F L n) (R : Subgroup (W F × W L)) : Prop :=
  Graph C R ∧
  (∀ V, Window n V → ∃ U, Window n U ∧ Paired R V U) ∧
  (∀ U, Window n U → ∃ V, Window n V ∧ Paired R V U) ∧
  ∀ V U, Window n V → Window n U → Paired R V U →
    (∀ g h, (g,h) ∈ R → LinearMap.det (V.ρ g) = LinearMap.det (U.ρ h)) ∧
    ∀ (ψ : LocalAddCharData F) (φ : LocalAddCharData L), ψ.conductor = -1 →
      φ.conductor = -1 → C.CompatibleAdd ψ φ →
      ∀ g h, (g,h) ∈ R → Full.degree F g = 1 → Full.degree L h = 1 ∧
        ∀ s : ℂ, standardL F V g s = standardL L U h s ∧ epsilon F V ψ s = epsilon L U φ s

/-- Evaluating the all-rank comparison on any related geometric lifts
removes the auxiliary Frobenius choice from the epsilon identity. -/
theorem DeligneGraph.epsilon_eq (hd : DeligneGraph C R) (V : FDRep ℂ (W F))
    (U : FDRep ℂ (W L)) (hv : Window n V) (hu : Window n U) (hp : Paired R V U)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (ha : C.CompatibleAdd ψ φ)
    (s : ℂ) : epsilon F V ψ s = epsilon L U φ s := by
  obtain ⟨g,hg⟩ := Full.geometric_exists F
  obtain ⟨h,hh⟩ := hd.1.1 g
  exact (((hd.2.2.2 V U hv hu hp).2 ψ φ hψ hφ ha g h hh hg).2 s).2

private def reverse (R : Subgroup (W F × W L)) : Subgroup (W L × W F) :=
  R.comap MulEquiv.prodComm.toMonoidHom

private theorem Graph.reverse_graph (hr : Graph C R) : Graph C.symm (reverse R) :=
  ⟨hr.2.1, hr.1, hr.2.2.2.1, hr.2.2.1,
    fun h g hg => (C.rel_symm_iff _ _).mpr (hr.2.2.2.2 g h hg)⟩

variable {V : FDRep ℂ (W F)} {U : FDRep ℂ (W L)}

private theorem Paired.reverse_pair (hp : Paired R V U) : Paired (reverse R) U V := by
  obtain ⟨T,ht⟩ := hp
  refine ⟨T.symm, fun h g hg u => ?_⟩
  apply T.injective
  rw [LinearEquiv.apply_symm_apply, ht g h hg, LinearEquiv.apply_symm_apply]

/-- A subspace stable under the second action pulls back to a subspace
stable under the first action. -/
theorem Paired.irreducible (hp : Paired R V U) (hr : Graph C R)
    (hi : LocalWeil.Irreducible F V) : LocalWeil.Irreducible L U := by
  obtain ⟨T,ht⟩ := hp
  refine ⟨fun S hS => ?_, T.finrank_eq ▸ hi.2⟩
  have hs : ∀ g v, v ∈ S.comap T.toLinearMap → V.ρ g v ∈ S.comap T.toLinearMap := by
    intro g v hv
    obtain ⟨h,hg⟩ := hr.1 g
    change T (V.ρ g v) ∈ S
    rw [ht g h hg]
    exact hS h (T v) hv
  have he := Submodule.map_comap_eq_of_surjective (f := T.toLinearMap) T.surjective S
  rcases hi.1 _ hs with h | h
  · left
    rw [h, Submodule.map_bot] at he
    exact he.symm
  · right
    rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr T.surjective] at he
    exact he.symm

private theorem Paired.change_right {U' : FDRep ℂ (W L)} (hp : Paired R V U)
    (i : U ≅ U') : Paired R V U' := by
  obtain ⟨T,ht⟩ := hp
  refine ⟨T.trans (FDRep.isoToLinearEquiv i), fun g h hg v => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ht g h hg, FDRep.Iso.conj_ρ i]
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- Uniqueness on the actual rank-three isomorphism classes. -/
theorem Paired.class_unique {u u' : WeilClass L} (hp : Paired R V u.out.rep)
    (hp' : Paired R V u'.out.rep) (hr : Graph C R) : u = u' := by
  obtain ⟨T,ht⟩ := hp.unique hp' hr
  have h : u.out.cls = u'.out.cls := by
    apply (Weil.cls_eq_iff _ _).mpr
    refine ⟨Action.mkIso T.toFGModuleCatIso (fun g => ?_)⟩
    ext : 1
    change T.toLinearMap.comp (u.out.rep.ρ g) = (u'.out.rep.ρ g).comp T.toLinearMap
    exact LinearMap.ext (ht g)
  exact (Quotient.out_eq u).symm.trans (h.trans (Quotient.out_eq u'))

/-- The positive integral upper cutoff is exactly the strict Swan window
in dimension three. -/
theorem window_iff (hn : 0 < n) (v : Weil F) :
    Window n v.rep ↔ swan F v.rep < 3*n := by
  rw [Window, and_iff_right v.sm, ← upperFixed_top,
    (single_break F v.rep v.sm v.irr _ (by positivity)).2, v.dim, mul_comm]
  exact_mod_cast Iff.rfl

private theorem Graph.partner (hr : Graph C R) (hn : 0 < n)
    (hf : ∀ V, Window n V → ∃ U, Window n U ∧ Paired R V U) (r : WeilWindow F n) :
    ∃ s : WeilWindow L n, Paired R r.val.out.rep s.val.out.rep := by
  obtain ⟨U,hu,hp⟩ := hf _ ((window_iff hn r.val.out).mpr r.property)
  have hd : Module.finrank ℂ U = 3 := by
    obtain ⟨T,_⟩ := hp
    exact T.finrank_eq.symm.trans r.val.out.dim
  let u : Weil L := ⟨U,hd,hu.1,hp.irreducible hr r.val.out.irr⟩
  obtain ⟨φ,_⟩ := CubicResidueData.exists_conductor_neg_one L
  have hs : u.cls.swan < 3*n := by
    rw [u.swan_cls φ]
    exact (window_iff hn u).mp hu
  obtain ⟨i⟩ := (Weil.cls_eq_iff u.cls.out u).mp (Quotient.out_eq _)
  exact ⟨⟨u.cls,hs⟩,hp.change_right i.symm⟩

/-- Restriction of the all-rank relation to rank three, before comparing
any local constants. -/
theorem Graph.rank_three (hr : Graph C R) (hn : 0 < n)
    (hf : ∀ V, Window n V → ∃ U, Window n U ∧ Paired R V U)
    (hb : ∀ U, Window n U → ∃ V, Window n V ∧ Paired R V U) :
    ∃ e : WeilWindow F n ≃ WeilWindow L n,
      ∀ r s, e r = s ↔ WeilTransport.Paired R r.val.out.rep s.val.out.rep := by
  choose f h using hr.partner hn hf
  have hinj : Function.Injective f := by
    intro r r' he
    have hp := h r
    rw [he] at hp
    exact Subtype.ext (hp.reverse_pair.class_unique (h r').reverse_pair hr.reverse_graph)
  have hsurj : Function.Surjective f := by
    intro s
    have hb' : ∀ U, Window n U → ∃ V, Window n V ∧ Paired (reverse R) U V := by
      intro U hu
      obtain ⟨V,hv,hp⟩ := hb U hu
      exact ⟨V,hv,hp.reverse_pair⟩
    obtain ⟨r,hp⟩ := hr.reverse_graph.partner hn hb' s
    exact ⟨r, Subtype.ext ((h r).class_unique hp.reverse_pair hr)⟩
  refine ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,fun r s => ?_⟩
  rw [Equiv.ofBijective_apply]
  exact ⟨fun he => he ▸ h r, fun hp => Subtype.ext ((h r).class_unique hp hr)⟩

/-- Any smooth pair intertwining the graph is automatically trivial on
both kernels. This also applies after a compatible character twist. -/
theorem Paired.windows (hp : Paired R V U) (hr : Graph C R)
    (hv : smooth F V) (hu : smooth L U) : Window n V ∧ Window n U := by
  obtain ⟨T,ht⟩ := hp
  refine ⟨⟨hv,fun g hg => ?_⟩,⟨hu,fun h hh => ?_⟩⟩
  · apply LinearMap.ext
    intro v
    apply T.injective
    rw [ht g 1 ((hr.2.2.1 g).mpr hg), map_one, Module.End.one_apply, Module.End.one_apply]
  · apply LinearMap.ext
    intro u
    obtain ⟨v,rfl⟩ := T.surjective u
    rw [← ht 1 h ((hr.2.2.2.1 h).mpr hh), map_one, Module.End.one_apply, Module.End.one_apply]

/-- The equality of epsilon factors as functions of the complex variable
recovers the Artin exponent. The graph also identifies the inertia invariants. -/
theorem Paired.swan_eq (hp : Paired R V U) (hd : DeligneGraph C R)
    (hn : 0 < n) (hv : smooth F V) (hu : smooth L U) : swan F V = swan L U := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨φ,hφ,ha⟩ := C.exists_compatibleAdd hn ψ hψ
  obtain ⟨hw,hw'⟩ := hp.windows hd.1 hv hu
  have he := hd.epsilon_eq V U hw hw' hp ψ φ hψ hφ ha
  obtain ⟨P,_⟩ := hp.invariants hd.1
  obtain ⟨T,_⟩ := hp
  have hexp := EpsilonPower.exponent_recovery F (m := (artinConductor F V : ℤ) +
      (Module.finrank ℂ V : ℤ) * ψ.conductor) (n := (artinConductor L U : ℤ) +
      (Module.finrank ℂ U : ℤ) * φ.conductor) (b := (central L U φ : ℂ))
      (central F V ψ).ne_zero (fun s => by
        rw [show (central F V ψ : ℂ) * _ = epsilon F V ψ s from rfl, he, epsilon,
          EpsilonPower.power, EpsilonPower.power, C.residueCard_eq hn])
  rw [T.finrank_eq,hψ,hφ] at hexp
  have hArtin : artinConductor F V = artinConductor L U := by omega
  rw [swan,swan,hArtin,T.finrank_eq,P.finrank_eq]

/-- Agreement on recMap pairs extends to every corresponding pair of
multiplicative elements, since the determinant has conductor at most n. -/
theorem Paired.det_compatible {v : Weil F} {u : Weil L} (hp : Paired R v.rep u.rep)
    (hr : Graph C R) (hn : 0 < n) : C.Compatible v.det u.det := by
  have hs := (window_iff hn v).mp (hp.windows hr v.sm u.sm).1
  have hdet := determinant_swan_le F v.rep v.sm v.irr
    (canonicalLocalQuasiCharData F v.det) v.det_spec
  rw [v.dim] at hdet
  obtain ⟨η,_,hη⟩ := C.exists_compatible hn v.det (by omega)
  have hηu : η = u.det := by
    apply ContinuousMonoidHom.ext
    intro y
    obtain ⟨h,rfl⟩ := (reciprocity L).1 y
    obtain ⟨g,hg⟩ := hr.2.1 h
    rw [← hη _ _ (hr.2.2.2.2 g h hg)]
    change lift F v.det g = lift L u.det h
    rw [← v.det_spec, ← u.det_spec]
    exact Units.ext (hp.determinant g h hg)
  exact hηu ▸ hη

theorem Paired.twist {v : Weil F} {u : Weil L} (hp : Paired R v.rep u.rep)
    (hr : Graph C R) {ν : ContinuousQuasiChar F} {η : ContinuousQuasiChar L}
    (hc : C.Compatible ν η) : Paired R (v.twist ν).rep (u.twist η).rep := by
  obtain ⟨T,ht⟩ := hp
  refine ⟨T, fun g h hg x => ?_⟩
  change T ((ν (recMap F g) : ℂ) • v.rep.ρ g x) =
    (η (recMap L h) : ℂ) • u.rep.ρ h (T x)
  rw [map_smul,ht g h hg,hc _ _ (hr.2.2.2.2 g h hg)]

/-- The equivalence cut out by the graph satisfies all the class-level
transport properties used in the comparison. -/
theorem DeligneGraph.transport (hd : DeligneGraph C R) (hn : 0 < n) :
    ∃ e : WeilWindow F n ≃ WeilWindow L n, C.Transport e ∧
      ∀ r s, e r = s ↔ WeilTransport.Paired R r.val.out.rep s.val.out.rep := by
  obtain ⟨e,he⟩ := hd.1.rank_three hn hd.2.1 hd.2.2.1
  have hp (r : WeilWindow F n) := (he r (e r)).mp rfl
  refine ⟨e,⟨fun r => ?_,fun r => ?_,?_⟩,he⟩
  · exact ((hp r).swan_eq hd hn r.val.out.sm (e r).val.out.sm).symm
  · have hc := (hp r).det_compatible hd.1 hn
    rw [← show r.val.out.cls = r.val from Quotient.out_eq _,
      ← show (e r).val.out.cls = (e r).val from Quotient.out_eq _]
    exact hc
  · intro ψ φ hψ hφ ha r ν η _ _ hc s
    have ht := (hp r).twist hd.1 hc
    obtain ⟨hw,hw'⟩ := ht.windows hd.1 (r.val.out.twist ν).sm ((e r).val.out.twist η).sm
    rw [← show r.val.out.cls = r.val from Quotient.out_eq _,
      ← show (e r).val.out.cls = (e r).val from Quotient.out_eq _]
    exact hd.epsilon_eq _ _ hw hw' ht ψ φ hψ hφ ha s

end WeilTransport

open WeilTransport (DeligneGraph all_ranks)

/-- Choose the single all-rank graph and its restriction simultaneously. -/
theorem Proximity.exists_graph_transport (C : Proximity F L n) (hn : 0 < n) :
    ∃ (R : Subgroup (W F × W L)) (e : WeilWindow F n ≃ WeilWindow L n),
      DeligneGraph C R ∧ C.Transport e ∧
      ∀ r s, e r = s ↔ WeilTransport.Paired R r.val.out.rep s.val.out.rep := by
  obtain ⟨R,hR⟩ : ∃ R, DeligneGraph C R := all_ranks C hn
  obtain ⟨e,he⟩ := hR.transport hn
  exact ⟨R,e,hR,he⟩

/-- The class-level transport alone no longer needs a separate rank-three
form of the close-fields input. -/
theorem Proximity.exists_transport_of_quotient (C : Proximity F L n) (hn : 0 < n) :
    ∃ e : WeilWindow F n ≃ WeilWindow L n, C.Transport e := by
  obtain ⟨_,e,_,he,_⟩ := C.exists_graph_transport hn
  exact ⟨e,he⟩

namespace Proximity.TypeTransfer

variable [CharP (ResidueField F) 3] [CharP (ResidueField L) 3]
  {m : ℕ} {a : AutoClass F} {b : AutoClass L}

/-- Pull back the specified parameter along any fixed all-rank graph. -/
theorem comparison_on_graph (ht : C.TypeTransfer m a b) (hlim : 2*m < 3*n)
    (hp : ¬ 3 ∣ m) (hd : DeligneGraph C R)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hadd : C.CompatibleAdd ψ φ)
    (s : WeilClass L) (hs : Match φ b s) :
    ∃ r : WeilWindow F n, WeilTransport.Paired R r.val.out.rep s.out.rep ∧ Match ψ a r.val := by
  obtain ⟨e,he,hgraph⟩ := hd.transport (by omega)
  obtain ⟨hw,hm⟩ := ht.comparison hlim hp e he ψ φ hψ hφ hadd s hs
  exact ⟨e.symm ⟨s,hw⟩,(hgraph _ ⟨s,hw⟩).mp (e.apply_symm_apply _),hm⟩

/-- The comparison applies to every representative of the transported
parameter. Uniqueness here uses only the graph and its projections. -/
theorem match_of_paired (ht : C.TypeTransfer m a b) (hlim : 2*m < 3*n)
    (hp : ¬ 3 ∣ m) (hd : DeligneGraph C R)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hadd : C.CompatibleAdd ψ φ)
    (r : WeilClass F) (s : WeilClass L) (hs : Match φ b s)
    (hr : WeilTransport.Paired R r.out.rep s.out.rep) : Match ψ a r := by
  obtain ⟨r',hr',hm⟩ := ht.comparison_on_graph hlim hp hd ψ φ hψ hφ hadd s hs
  rw [hr.reverse_pair.class_unique hr'.reverse_pair hd.1.reverse_graph]
  exact hm

/-- Conversely, the local uniqueness theorem identifies the matching
parameter with the graph partner, independently of the chosen equivalence. -/
theorem match_iff_paired (ht : C.TypeTransfer m a b) (hlim : 2*m < 3*n)
    (hp : ¬ 3 ∣ m) (hd : DeligneGraph C R)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hadd : C.CompatibleAdd ψ φ)
    (r : WeilClass F) (s : WeilClass L) (hs : Match φ b s) :
    Match ψ a r ↔ WeilTransport.Paired R r.out.rep s.out.rep := by
  refine ⟨fun h => ?_,ht.match_of_paired hlim hp hd ψ φ hψ hφ hadd r s hs⟩
  obtain ⟨r',hr',hm⟩ := ht.comparison_on_graph hlim hp hd ψ φ hψ hφ hadd s hs
  obtain ⟨e,he,_⟩ := GL3LLC.RankThree.Direct.supercuspidal F
  have H (x : WeilClass F) : Match ψ a x → e a = x :=
    fun Hx => (he.1 ψ a x).mp ((standardMatch_iff ψ hψ a x).mpr Hx)
  rw [(H r h).symm.trans (H r'.val hm)]
  exact hr'

/-- Even if the equivalence in the class-level comparison was chosen
independently, its inverse at this parameter is the same on every
all-rank graph for the fixed pointed triple. -/
theorem inverse_is_paired (ht : C.TypeTransfer m a b) (hlim : 2*m < 3*n)
    (hp : ¬ 3 ∣ m) (e : WeilWindow F n ≃ WeilWindow L n) (he : C.Transport e)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hadd : C.CompatibleAdd ψ φ)
    (s : WeilClass L) (hs : Match φ b s) :
    ∃ hw : s.swan < 3*n, Match ψ a (e.symm ⟨s,hw⟩).val ∧
      ∀ R, DeligneGraph C R → WeilTransport.Paired R (e.symm ⟨s,hw⟩).val.out.rep s.out.rep := by
  obtain ⟨hw,hm⟩ := ht.comparison hlim hp e he ψ φ hψ hφ hadd s hs
  exact ⟨hw,hm,fun _ hd =>
    (ht.match_iff_paired hlim hp hd ψ φ hψ hφ hadd _ s hs).mp hm⟩

end Proximity.TypeTransfer

section Mixed

variable [CharZero F] [CharP (ResidueField F) 3] (e : ℤ) (he : 0 < e)
    (h3 : ord F (3 : F) = (e : WithTop ℤ))
    (π : ringOfIntegers F) (hπ : (ValuativeRel.valuation F).IsUniformizer (π : F))
    (a : AutoClass F) (h : 2*(a.swan:ℤ) < 3*e)

/-- Proposition A.3 at its sharp level. The transferred type, the
equal-characteristic Fourier parameter and the inverse Weil parameter
are exhibited on the same pointed triple and the same all-rank graph. -/
theorem local_small_conductor_comparison_on_graph (hp : ¬ 3 ∣ a.swan)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    let n := sharpLevel a.swan
    let C := sharpProximity e he h3 π hπ a h
    ∃ (R : Subgroup (W F × W (LaurentSeries (ResidueField F))))
      (g : WeilWindow F n ≃ WeilWindow (LaurentSeries (ResidueField F)) n)
      (b : AutoClass (LaurentSeries (ResidueField F)))
      (φ : LocalAddCharData (LaurentSeries (ResidueField F))) (r : WeilWindow F n),
      DeligneGraph C R ∧ C.Transport g ∧
      (∀ x y, g x = y ↔ WeilTransport.Paired R x.val.out.rep y.val.out.rep) ∧
      b.swan = a.swan ∧ C.AutoFactors a b ∧ C.TypeTransfer a.swan a b ∧
      φ.conductor = -1 ∧ C.CompatibleAdd ψ φ ∧ Match φ b (g r).val ∧
      WeilTransport.Paired R r.val.out.rep (g r).val.out.rep ∧ Match ψ a r.val := by
  let C := sharpProximity e he h3 π hπ a h
  obtain ⟨hn,_,hlim⟩ := sharp_bounds _ e h
  haveI : CharP (ResidueField (LaurentSeries (ResidueField F))) 3 :=
    residue_three (RingEquiv.refl (Trunc (LaurentSeries (ResidueField F)) 1)) (by decide)
  obtain ⟨R,g,hR,hg,hgraph⟩ := C.exists_graph_transport hn
  obtain ⟨b,hb,hf,ht⟩ := C.finite_type_transport a.swan (by omega) hp a rfl
  obtain ⟨φ,hφ,hadd⟩ := C.exists_compatibleAdd hn ψ hψ
  obtain ⟨e₀,he₀,_⟩ :=
    GL3LLC.DirectCheck.Checked.RankThree.Direct.equal_supercuspidal_fourier
      (LaurentSeries (ResidueField F))
  let s := e₀ b
  have hs : Match φ b s := (standardMatch_iff φ hφ _ _).mp ((he₀.1 φ b s).mpr rfl)
  obtain ⟨hw,hm⟩ := ht.comparison hlim hp g hg ψ φ hψ hφ hadd s hs
  let r := g.symm ⟨s,hw⟩
  refine ⟨R,g,b,φ,r,hR,hg,hgraph,hb,hf,ht,hφ,hadd,?_,(hgraph r _).mp rfl,hm⟩
  rw [show g r = ⟨s,hw⟩ from g.apply_symm_apply _]
  exact hs

/-- The original assertion of A.3 follows by forgetting the common graph. -/
theorem local_small_conductor_comparison_of_quotient (hp : ¬ 3 ∣ a.swan)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    let n := sharpLevel a.swan
    let C := sharpProximity e he h3 π hπ a h
    ∃ (g : WeilWindow F n ≃ WeilWindow (LaurentSeries (ResidueField F)) n)
      (b : AutoClass (LaurentSeries (ResidueField F)))
      (φ : LocalAddCharData (LaurentSeries (ResidueField F))) (r : WeilWindow F n),
      C.Transport g ∧ b.swan = a.swan ∧ C.AutoFactors a b ∧ C.TypeTransfer a.swan a b ∧
      φ.conductor = -1 ∧ C.CompatibleAdd ψ φ ∧ Match φ b (g r).val ∧ Match ψ a r.val := by
  obtain ⟨_,g,b,φ,r,_,hg,_,hb,hf,ht,hφ,hadd,hs,_,hm⟩ :=
    local_small_conductor_comparison_on_graph e he h3 π hπ a h hp ψ hψ
  exact ⟨g,b,φ,r,hg,hb,hf,ht,hφ,hadd,hs,hm⟩

end Mixed
end
end GL3LLC.CloseFields
