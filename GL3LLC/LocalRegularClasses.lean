import GL3LLC.ManuscriptGlobalAudit

/-!
# A.2. Regular inducing classes at unrestricted central value

Work with the actual irreducible representations of the Iwahori
normalizer, modulo intertwining equivalence. The sole extra condition
is occurrence of a regular weight. We deduce the next-layer kernel,
normalize the central generator by an unramified character, and recover
a RegularInducingType by undoing that twist. Thus induction and its
dimension are conclusions, with no chosen central value in the domain.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet IwahoriUnits Section17Supercuspidal IwahoriNormalizer
  VectorInduction CompactLineCriterion FiniteIrreducible CubicResidueData RankThree

noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n m : ℕ} {C : Proximity F L n}
  {π : Fˣ} {hπ : ord F (π:F) = 1}

/-- Regularity uses a nonzero vector of a weight whose three graded
coefficients are units. The ambient group is K itself. -/
def RegularWeight (π : Fˣ) (hπ : ord F (π:F) = 1) (m : ℕ) (A : Irrep (K F)) : Prop :=
  ∃ (hm : 0 < m) (θ : FiniteAddChar (ResidueField F)), θ ≠ 1 ∧
    ∃ (d : Coeff F) (v : A.space), v ≠ 0 ∧ ∀ g : U F (m:ℤ) (by omega),
      A.rep ⟨g.val,U_le_K F _ _ g.property⟩ v =
        (gradedChar π hπ (m:ℤ) (by omega) θ d g : ℂ) • v

/-- A subtype of the quotient by genuine K-intertwining equivalence.
No automorphic class, scalar, or twist is part of a point. -/
abbrev RegularTypeClass (π : Fˣ) (hπ : ord F (π:F) = 1) (m : ℕ) :=
  {c : FiniteIrreducible.Class (K F) //
    ∃ A : Irrep (K F), A.cls = c ∧ RegularWeight π hπ m A}

namespace RegularWeight

variable {A : Irrep (K F)}

theorem congr (h : RegularWeight π hπ m A) {B : Irrep (K F)} (he : A.cls = B.cls) :
    RegularWeight π hπ m B := by
  obtain ⟨e⟩ := (Irrep.cls_eq_iff A B).mp he
  obtain ⟨hm,θ,hθ,d,v,hv,hg⟩ := h
  refine ⟨hm,θ,hθ,d,e.toLinearEquiv v,
    (map_ne_zero_iff _ e.toLinearEquiv.injective).mpr hv,?_⟩
  intro g
  rw [← map_smul,← hg]
  exact (e.toIntertwiningMap.isIntertwining _ _ _ _).symm

/-- Triviality on the full next layer follows by normality. -/
theorem deep (h : RegularWeight π hπ m A) :
    (U F ((m:ℤ)+1) (by omega)).subgroupOf (K F) ≤ A.rep.ker := by
  obtain ⟨hm,θ,_,d,v,hv,hg⟩ := h
  apply normal_fixed A.rep A.irr _ v hv
  intro g hdeep
  have hh : g.val ∈ U F ((m:ℤ)+1) (by omega) := hdeep
  let x : U F (m:ℤ) (by omega) := ⟨g.val, U_antitone F _ _ (by omega) hh⟩
  have he := hg x
  rw [gradedChar_trivial π hπ _ _ θ d x hh,Units.val_one,one_smul] at he
  exact he

/-- Every central element acts through one nonzero scalar, by the
invariance of its eigenspaces. -/
theorem scalar (A : Irrep (K F)) (x : Fˣ) :
    ∃ z : ℂˣ, ∀ v, A.rep (scalarK F x) v = (z:ℂ) • v := by
  have hi := (irreducible_criterion _).mp A.irr
  letI : Nontrivial A.space := hi.1
  let T : Module.End ℂ A.space := A.rep (scalarK F x)
  obtain ⟨c,hc⟩ := T.exists_eigenvalue
  have he : T.eigenspace c = ⊤ := by
    apply hi.2 _ _ (Module.End.hasEigenvalue_iff.mp hc)
    intro g v hv
    rw [Module.End.mem_eigenspace_iff,← Module.End.mul_apply,
      show T * A.rep g = A.rep g * T from ((commute_scalar g x).symm.map A.rep).eq,
      Module.End.mul_apply,Module.End.mem_eigenspace_iff.mp hv,map_smul]
  have hv (v : A.space) : T v = c • v :=
    Module.End.mem_eigenspace_iff.mp (show v ∈ T.eigenspace c by rw [he]; exact Submodule.mem_top)
  have hn : c ≠ 0 := by
    intro h
    obtain ⟨v,hv'⟩ := exists_ne (0 : A.space)
    have heq := congrArg (A.rep (scalarK F x)⁻¹) (hv v)
    unfold T at heq
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,
      h,zero_smul,map_zero] at heq
    exact hv' heq
  exact ⟨Units.mk0 c hn,hv⟩

private theorem unramified_cube (π : Fˣ) (hπ : ord F (π:F) = 1) (c : ℂˣ) :
    ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧ ν π ^ 3 = c⁻¹ := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ)⁻¹ (by decide : 0 < 3)
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (3:ℕ) ≠ 0)] at hz
    exact inv_ne_zero c.ne_zero hz.symm
  obtain ⟨ν,hu,hv⟩ := LocalWeil.exists_unramified_value F π hπ (Units.mk0 z hn)
  refine ⟨ν,hu,Units.ext ?_⟩
  rw [hv,Units.val_pow_eq_pow_val,Units.val_mk0,hz,Units.val_inv_eq_inv_val]

private theorem normalize (π : Fˣ) (hπ : ord F (π:F) = 1) (A : Irrep (K F)) :
    ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧
      scalarK F π ∈ (twistType (K F) A.rep ν).ker := by
  obtain ⟨c,hc⟩ := scalar A π
  obtain ⟨ν,hu,hv⟩ := unramified_cube π hπ c
  refine ⟨ν,hu,?_⟩
  have hd : Matrix.GeneralLinearGroup.det (scalarK F π).val = π ^ 3 := by
    apply Units.ext
    change Matrix.det (algebraMap F (Mat F) (π:F)) = ↑(π ^ 3)
    simp [Algebra.algebraMap_eq_smul_one]
  apply LinearMap.ext
  intro v
  rw [twistType_apply,hd,map_pow,hv,Units.val_inv_eq_inv_val,hc,
    inv_smul_smul₀ c.ne_zero,Module.End.one_apply]

private theorem twist_layer (A : Irrep (K F)) (ν : ContinuousQuasiChar F)
    (hu : ∀ u ∈ unitGroup F, ν u = 1) {j : ℤ} {hj : 0 < j}
    (g : K F) (hg : g.val ∈ U F j hj) (v : A.space) :
    twistType (K F) A.rep ν g v = A.rep g v := by
  have hd : Matrix.GeneralLinearGroup.det g.val ∈ unitGroup F :=
    (mem_unitGroup_iff_ord_eq_zero _ _).mpr ((mem_I F _).mp (U_le_I F _ _ hg)).det_order
  rw [twistType_apply,hu _ hd,Units.val_one,one_smul]

/-- The regular-weight condition alone suffices to produce the actual
regular inducing datum at its original central character. -/
theorem induces [CharP (ResidueField F) 3] (h : RegularWeight π hπ m A) (hp : ¬ 3 ∣ m) :
    ∃ a : AutoClass F, RegularInducingType π hπ m a A.rep := by
  obtain ⟨ν,hu,hz⟩ := normalize π hπ A
  let Λ := twistType (K F) A.rep ν
  have hi : Λ.IsIrreducible := twistType_irreducible _ _ ν A.irr
  have hker : denominator π m ≤ Λ.ker := by
    refine sup_le (Subgroup.zpowers_le.mpr hz) ?_
    intro g hg
    have hf : A.rep g = 1 := h.deep hg
    apply LinearMap.ext
    intro v
    exact (twist_layer A ν hu g (show g.val ∈ U F ((m:ℤ)+1) (by omega) from hg) v).trans
      (DFunLike.congr_fun hf v)
  let Ω : Representation ℂ (Kbar π m) A.space := QuotientGroup.lift _ Λ hker
  let B : Irrep (Kbar π m) :=
    { space := A.space, rep := Ω,
      irr := (irreducible_quotient Ω _ (project_surjective π m)).mp hi }
  obtain ⟨hm,θ,hθ,d,v,hv,hg⟩ := h
  have hr : Regular (Hbar π m hm) (regularChars π hπ m hm θ) B.cls := by
    apply (regular_vector_iff π hπ m hm θ B).mpr
    refine ⟨d,v,hv,fun g => ?_⟩
    exact (twist_layer A ν hu _ g.property v).trans (hg g)
  have hs := regular_supercuspidal π hπ m hm hp θ hθ B hr
  have hu' : ∀ u ∈ unitGroup F, ν⁻¹ u = 1 := by
    intro u h
    change (ν u)⁻¹ = 1
    rw [hu u h,inv_one]
  have hB := twisted_inducing_type π hπ m hm hp θ hθ B hr hs ν⁻¹ hu'
  change RegularInducingType π hπ m _ (twistType (K F) Λ ν⁻¹) at hB
  have cancel : twistType (K F) Λ ν⁻¹ = A.rep := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro w
    rw [twistType_apply,show Λ = twistType (K F) A.rep ν from rfl,twistType_apply]
    rw [show ∀ x, ν⁻¹ x = (ν x)⁻¹ from fun _ => rfl,Units.val_inv_eq_inv_val]
    exact inv_smul_smul₀ (ν (Matrix.GeneralLinearGroup.det g.val)).ne_zero (A.rep g w)
  rw [cancel] at hB
  exact ⟨_,hB⟩

end RegularWeight

namespace RegularTypeClass

variable (x : RegularTypeClass π hπ m)

theorem weight {A : Irrep (K F)} (hA : A.cls = x.val) : RegularWeight π hπ m A := by
  obtain ⟨B,hB,h⟩ := x.property
  exact h.congr (hB.trans hA.symm)

theorem out_weight : RegularWeight π hπ m x.val.out :=
  weight x (Quotient.out_eq _)

private theorem same_induction {a b : AutoClass F} {A B : Irrep (K F)}
    (ha : RegularInducingType π hπ m a A.rep) (hb : RegularInducingType π hπ m b B.rep)
    (he : A.cls = B.cls) : a = b := by
  obtain ⟨R,rfl⟩ := Auto.cls_surjective a
  obtain ⟨S,rfl⟩ := Auto.cls_surjective b
  obtain ⟨i⟩ := (Irrep.cls_eq_iff A B).mp he
  obtain ⟨e⟩ := (isInduced_iff_equiv _).mp (ha.induced R rfl)
  obtain ⟨f⟩ := (isInduced_iff_equiv _).mp (hb.induced S rfl)
  exact (Auto.cls_eq_iff _ _).mpr ⟨e.trans ((transferEquiv i).trans f.symm)⟩

variable [CharP (ResidueField F) 3]

/-- Compact induction on equivalence classes of the entire normalizer. -/
def induction (hp : ¬ 3 ∣ m) : {a : AutoClass F // a.swan = m} :=
  ⟨((out_weight x).induces hp).choose, ((out_weight x).induces hp).choose_spec.swan⟩

theorem induction_spec (hp : ¬ 3 ∣ m) {A : Irrep (K F)} (hA : A.cls = x.val) :
    RegularInducingType π hπ m (induction x hp).val A.rep := by
  obtain ⟨a,ha⟩ := (weight x hA).induces hp
  have he : (induction x hp).val = a :=
    same_induction ((out_weight x).induces hp).choose_spec ha ((Quotient.out_eq _).trans hA.symm)
  rwa [he]

theorem induction_eq_iff (hp : ¬ 3 ∣ m) {a : AutoClass F} {A : Irrep (K F)}
    (ha : RegularInducingType π hπ m a A.rep) :
    (induction x hp).val = a ↔ x.val = A.cls := by
  have ho : x.val.out.cls = x.val := Quotient.out_eq _
  have h := induction_spec x hp ho
  constructor
  · intro he
    rw [he] at h
    exact ho.symm.trans ((Irrep.cls_eq_iff _ _).mpr (h.unique ha hp))
  · intro he
    exact same_induction h ha (ho.trans he)

theorem induction_injective (hp : ¬ 3 ∣ m) :
    Function.Injective (fun x : RegularTypeClass π hπ m => induction x hp) := by
  intro x y h
  have hy : y.val.out.cls = y.val := Quotient.out_eq _
  exact Subtype.ext (((induction_eq_iff x hp (induction_spec y hp hy)).mp
    (congrArg Subtype.val h)).trans hy)


/-- An arbitrary representative realizes the indicated compact induction,
in both directions. -/
theorem induction_iff (hp : ¬ 3 ∣ m) {A : Irrep (K F)} (hA : A.cls = x.val) (R : Auto F) :
    (induction x hp).val = R.cls ↔ IsInduced (K F) A.rep R.rep := by
  have ht := induction_spec x hp hA
  refine ⟨fun h => ht.induced R h.symm,?_⟩
  intro h
  obtain ⟨S,hS⟩ := Auto.cls_surjective (induction x hp).val
  obtain ⟨e⟩ := (isInduced_iff_equiv _).mp (ht.induced S hS)
  obtain ⟨f⟩ := (isInduced_iff_equiv _).mp h
  exact hS.symm.trans ((Auto.cls_eq_iff _ _).mpr ⟨e.trans f.symm⟩)

/-- Surjectivity by normalizing the automorphic class and untwisting the
regular representation of the finite normalizer quotient. This works
over one local field without choosing a close partner. -/
theorem induction_surjective (hp : ¬ 3 ∣ m) :
    Function.Surjective (fun x : RegularTypeClass π hπ m => induction x hp) := by
  intro a
  obtain ⟨ν,hu,hs,hz⟩ := a.val.prime_normalize (by rwa [a.property]) (ringChar.eq _ 3) π hπ
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  obtain ⟨R,hR⟩ := Auto.cls_surjective (a.val.twist ν)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (by simp [h])
  have hsw := hs.trans a.property
  rw [← hR,R.swan_cls ψ hψ] at hsw
  obtain ⟨B,hr,_,hi⟩ := exists_regular_type π hπ m hm hp ψ hψ (ringChar.eq _ 3)
    R.rep R.superc hsw (hz R hR)
  have ht := basePsi_ne_one F ψ hψ
  have hb := regular_supercuspidal π hπ m hm hp _ ht B hr
  have hu' : ∀ u ∈ unitGroup F, ν⁻¹ u = 1 := by
    intro u h
    change (ν u)⁻¹ = 1
    rw [hu u h,inv_one]
  have hT := twisted_inducing_type π hπ m hm hp _ ht B hr hb ν⁻¹ hu'
  have he : (compactAuto B hb).cls = a.val.twist ν :=
    ((Auto.cls_eq_iff R (compactAuto B hb)).mpr ((isInduced_iff_equiv _).mp hi)).symm.trans hR
  rw [he,AutoClass.twist_cancel] at hT
  let A : Irrep (K F) :=
    { space := B.space, rep := twistType (K F) (inflate π m B) ν⁻¹, irr := hT.irr }
  let y : RegularTypeClass π hπ m := ⟨A.cls,A,rfl,hT.regular⟩
  exact ⟨y,Subtype.ext ((induction_eq_iff y hp (A := A) hT).mpr rfl)⟩

def inductionEquiv (π : Fˣ) (hπ : ord F (π:F) = 1) (m : ℕ) (hp : ¬ 3 ∣ m) :
    RegularTypeClass π hπ m ≃ {a : AutoClass F // a.swan = m} :=
  Equiv.ofBijective (fun x => induction x hp) ⟨induction_injective hp,induction_surjective hp⟩

end RegularTypeClass

/-- Actual equality of the paired operators after a single change of
basis, for any two representatives, possibly on different spaces. -/
def Identified (C : Proximity F L n)
    (x : RegularTypeClass C.leftUnit C.ord_leftUnit m)
    (y : RegularTypeClass C.rightUnit C.ord_rightUnit m) : Prop :=
  ∀ (A : Irrep (K F)) (B : Irrep (K L)), A.cls = x.val → B.cls = y.val →
    ∃ e : A.space ≃ₗ[ℂ] B.space, ∀ g k, C.Paired g k → ∀ v,
      e (A.rep g v) = B.rep k (e v)

namespace RegularTypeClass

/-- The central scalar read directly from the action of the type. -/
def central (x : RegularTypeClass π hπ m) (u : Fˣ) : ℂˣ :=
  (RegularWeight.scalar x.val.out u).choose

theorem central_action (x : RegularTypeClass π hπ m) {A : Irrep (K F)}
    (hA : A.cls = x.val) (u : Fˣ) (v : A.space) :
    A.rep (scalarK F u) v = (central x u : ℂ) • v := by
  obtain ⟨i⟩ := (Irrep.cls_eq_iff A x.val.out).mp (hA.trans (Quotient.out_eq _).symm)
  apply i.toLinearEquiv.injective
  rw [map_smul]
  exact (i.toIntertwiningMap.isIntertwining _ _ _ _).trans
    ((RegularWeight.scalar x.val.out u).choose_spec _)

end RegularTypeClass

open RegularTypeClass

variable {x : RegularTypeClass C.leftUnit C.ord_leftUnit m}
  {y y' : RegularTypeClass C.rightUnit C.ord_rightUnit m}

/-- Intertwining along the same pointed normalizer relation determines
the target uniquely even though no value for a scalar has been fixed. -/
theorem Identified.unique (h : C.Identified x y) (h' : C.Identified x y') (hn : 0 < n) :
    y = y' := by
  obtain ⟨A,ha,_⟩ := x.property
  obtain ⟨B,hb,_⟩ := y.property
  obtain ⟨D,hd,_⟩ := y'.property
  obtain ⟨e,he⟩ := h A B ha hb
  obtain ⟨f,hf⟩ := h' A D ha hd
  apply Subtype.ext
  rw [← hb,← hd,Irrep.cls_eq_iff]
  refine ⟨Representation.Equiv.mk (e.symm.trans f) ?_⟩
  intro k
  obtain ⟨g,hg⟩ := Paired.total C.symm hn k
  have hk : C.Paired g k := hg.symm
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  change f (e.symm (B.rep k (e w))) = D.rep k (f (e.symm (e w)))
  rw [← he g k hk,e.symm_apply_apply,e.symm_apply_apply,hf g k hk]

/-- All scalar values over the pointed multiplicative relation, including
both the unit quotient and the discrete central generator. -/
theorem Identified.central_eq (h : C.Identified x y) {u : Fˣ} {w : Lˣ} (hu : C.Rel u w) :
    central x u = central y w := by
  obtain ⟨A,ha,_⟩ := x.property
  obtain ⟨B,hb,_⟩ := y.property
  obtain ⟨e,he⟩ := h A B ha hb
  letI := PlaneEigenvector.nontrivial_of_irreducible A.rep A.irr
  obtain ⟨v,hv⟩ := exists_ne (0 : A.space)
  apply Units.ext
  apply smul_left_injective ℂ ((map_ne_zero_iff e e.injective).mpr hv)
  have hs := he _ _ (paired_scalar hu) v
  rw [central_action x ha,central_action y hb,map_smul] at hs
  exact hs

theorem Identified.uniformizer (h : C.Identified x y) :
    central x C.leftUnit = central y C.rightUnit :=
  h.central_eq C.rel_uniformizer

section Comparison

variable [CharP (ResidueField F) 3] [CharP (ResidueField L) 3]

theorem TypeTransfer.identified (hp : ¬ 3 ∣ m)
    (h : C.TypeTransfer m (induction x hp).val (induction y hp).val) :
    C.Identified x y := by
  obtain ⟨V,_,_,_,Λ,Δ,hΛ,hΔ,hpair⟩ := h
  intro A B ha hb
  obtain ⟨i⟩ := (induction_spec x hp ha).unique hΛ hp
  obtain ⟨j⟩ := hΔ.unique (induction_spec y hp hb) hp
  refine ⟨i.toLinearEquiv.trans j.toLinearEquiv,?_⟩
  intro g k hg v
  exact (congrArg j.toLinearEquiv ((i.toIntertwiningMap.isIntertwining _ _ g v).trans
    (hpair g k hg _).symm)).trans (j.toIntertwiningMap.isIntertwining _ _ k _)

end Comparison

section Congruence

/-- The congruence quotient K/U^(m+1), retaining the infinite cyclic
group of shifts. -/
abbrev ShiftQuotient (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) :=
  (K F) ⧸ (U F ((m:ℤ)+1) (by omega)).subgroupOf (K F)

def RegularTypeClass.onQuotient (x : RegularTypeClass π hπ m) : Irrep (ShiftQuotient F m) :=
  let Ω : Representation ℂ (ShiftQuotient F m) x.val.out.space :=
    QuotientGroup.lift _ x.val.out.rep (out_weight x).deep
  { space := x.val.out.space, rep := Ω,
    irr := (irreducible_quotient Ω _ (QuotientGroup.mk'_surjective _)).mp x.val.out.irr }

def shiftTransport (C : Proximity F L n) (hlim : m < 3*n) :
    ShiftQuotient F m ≃* ShiftQuotient L m :=
  C.normalizerEquiv (by omega) ((m:ℤ)+1) (by omega) (by omega)

theorem shiftTransport_apply (hlim : m < 3*n) {g : K F} {k : K L} (h : C.Paired g k) :
    C.shiftTransport hlim (QuotientGroup.mk g) = QuotientGroup.mk k :=
  C.normalizerEquiv_apply _ _ _ _ h

/-- A.2 transports the full congruence quotient by the pointed group
isomorphism, including the shifts with nonzero determinant order. -/
theorem identified_iff_push (hlim : m < 3*n) :
    C.Identified x y ↔ classEquiv (C.shiftTransport hlim) (onQuotient x).cls =
      (onQuotient y).cls := by
  let e := C.shiftTransport hlim
  have hx : x.val.out.cls = x.val := Quotient.out_eq _
  have hy : y.val.out.cls = y.val := Quotient.out_eq _
  rw [classEquiv_cls,Irrep.cls_eq_iff]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h _ _ hx hy
    refine ⟨Representation.Equiv.mk i ?_⟩
    intro t
    obtain ⟨s,rfl⟩ := e.surjective t
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ s
    obtain ⟨k,hg⟩ := Paired.total C (by omega) g
    apply LinearMap.ext
    intro v
    change i ((push e (onQuotient x)).rep (e (QuotientGroup.mk g)) v) =
      (onQuotient y).rep (e (QuotientGroup.mk g)) (i v)
    rw [push_apply,show e (QuotientGroup.mk g) = QuotientGroup.mk k from shiftTransport_apply hlim hg]
    exact hi g k hg v
  · rintro ⟨i⟩ A B ha hb
    obtain ⟨p⟩ := (Irrep.cls_eq_iff A _).mp (ha.trans hx.symm)
    obtain ⟨q⟩ := (Irrep.cls_eq_iff _ B).mp (hy.trans hb.symm)
    refine ⟨(p.toLinearEquiv.trans i.toLinearEquiv).trans q.toLinearEquiv,?_⟩
    intro g k hg v
    have h₁ : p.toLinearEquiv (A.rep g v) = x.val.out.rep g (p.toLinearEquiv v) :=
      p.toIntertwiningMap.isIntertwining _ _ _ _
    have h₂ : i.toLinearEquiv (x.val.out.rep g (p.toLinearEquiv v)) =
        y.val.out.rep k (i.toLinearEquiv (p.toLinearEquiv v)) := by
      have hi := i.toIntertwiningMap.isIntertwining _ _
        (C.shiftTransport hlim (QuotientGroup.mk g)) (p.toLinearEquiv v)
      rw [push_apply,shiftTransport_apply hlim hg] at hi
      exact hi
    simp only [LinearEquiv.trans_apply,h₁]
    exact (congrArg q.toLinearEquiv h₂).trans (q.toIntertwiningMap.isIntertwining _ _ k _)

end Congruence

variable [CharP (ResidueField F) 3] [CharP (ResidueField L) 3]

/-- The diagram with compact induction on both sides commutes. The
horizontal maps have the same graph, one tested on normalizer actions
and the other on the existing paired compact inductions. -/
theorem regular_type_bijection (C : Proximity F L n) (hlim : m < 3*n) (hp : ¬ 3 ∣ m) :
    ∃! e : RegularTypeClass C.leftUnit C.ord_leftUnit m ≃
          RegularTypeClass C.rightUnit C.ord_rightUnit m,
      ∀ x y, (C.Identified x y ↔ e x = y) ∧
        (C.TypeTransfer m (induction x hp).val (induction y hp).val ↔ e x = y) ∧
        (e x = y → C.AutoFactors (induction x hp).val (induction y hp).val) := by
  obtain ⟨f,hf⟩ := C.paired_induction_bijection hlim hp
  let i := inductionEquiv C.leftUnit C.ord_leftUnit m hp
  let j := inductionEquiv C.rightUnit C.ord_rightUnit m hp
  let e := i.trans (f.trans j.symm)
  have he (x : RegularTypeClass C.leftUnit C.ord_leftUnit m)
      (y : RegularTypeClass C.rightUnit C.ord_rightUnit m) :
      f (i x) = j y ↔ e x = y := by
    change f (i x) = j y ↔ j.symm (f (i x)) = y
    rw [Equiv.symm_apply_eq]
  have hid (x : RegularTypeClass C.leftUnit C.ord_leftUnit m) : C.Identified x (e x) :=
    TypeTransfer.identified hp ((hf (i x) (j (e x))).1.mpr ((he x (e x)).mpr rfl))
  refine ⟨e,?_,?_⟩
  · intro x y
    exact ⟨⟨fun h => (hid x).unique h (by omega),by rintro rfl; exact hid x⟩,
      (hf (i x) (j y)).1.trans (he x y),(hf (i x) (j y)).2 ∘ (he x y).mpr⟩
  · intro e' he'
    exact Equiv.ext fun x => (he' x (e x)).1.mp (hid x)

/-- The bijection given by the marked triple, independent of all choices
of unramified twists and representatives. -/
def regularTypeEquiv (C : Proximity F L n) (hlim : m < 3*n) (hp : ¬ 3 ∣ m) :
    RegularTypeClass C.leftUnit C.ord_leftUnit m ≃
      RegularTypeClass C.rightUnit C.ord_rightUnit m :=
  (C.regular_type_bijection hlim hp).exists.choose

theorem identified_iff (hlim : m < 3*n) (hp : ¬ 3 ∣ m) :
    C.Identified x y ↔ C.regularTypeEquiv hlim hp x = y :=
  ((C.regular_type_bijection hlim hp).exists.choose_spec x y).1

/-- The same correspondence is implemented by the normalizer isomorphism,
preserves the actual central scalars and identifies the twisted factors.
The Swan conductors are the second projections of the two inductions. -/
theorem regular_type_transport (C : Proximity F L n) (hlim : m < 3*n) (hp : ¬ 3 ∣ m)
    (x : RegularTypeClass C.leftUnit C.ord_leftUnit m) :
    let y := C.regularTypeEquiv hlim hp x
    C.Identified x y ∧
    classEquiv (C.shiftTransport hlim) (onQuotient x).cls = (onQuotient y).cls ∧
    (∀ u v, C.Rel u v → central x u = central y v) ∧
    central x C.leftUnit = central y C.rightUnit ∧
    C.TypeTransfer m (induction x hp).val (induction y hp).val ∧
    C.AutoFactors (induction x hp).val (induction y hp).val := by
  intro y
  obtain ⟨h₁,h₂,h₃⟩ := (C.regular_type_bijection hlim hp).exists.choose_spec x y
  have h := h₁.mpr rfl
  exact ⟨h,(identified_iff_push hlim).mp h,fun _ _ hrel => h.central_eq hrel,
    h.uniformizer,h₂.mpr rfl,h₃ rfl⟩

/-- Fixing any desired nonzero complex scalar on the two uniformizers
restricts the same bijection, with no quotient by unramified twists. -/
def centralValueEquiv (C : Proximity F L n) (hlim : m < 3*n) (hp : ¬ 3 ∣ m) (z : ℂˣ) :
    {x : RegularTypeClass C.leftUnit C.ord_leftUnit m // central x C.leftUnit = z} ≃
    {y : RegularTypeClass C.rightUnit C.ord_rightUnit m // central y C.rightUnit = z} :=
  (C.regularTypeEquiv hlim hp).subtypeEquiv fun x => by
    rw [(C.regular_type_transport hlim hp x).1.uniformizer]

theorem central_value_bijection (C : Proximity F L n) (hlim : m < 3*n) (hp : ¬ 3 ∣ m)
    (z : ℂˣ) :
    ∃! e : {x : RegularTypeClass C.leftUnit C.ord_leftUnit m // central x C.leftUnit = z} ≃
           {y : RegularTypeClass C.rightUnit C.ord_rightUnit m // central y C.rightUnit = z},
      ∀ x y, C.Identified x.val y.val ↔ e x = y := by
  refine ⟨C.centralValueEquiv hlim hp z,?_,?_⟩
  · intro x y
    rw [identified_iff hlim hp]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · intro e he
    apply Equiv.ext
    intro x
    exact (he x _).mp (C.regular_type_transport hlim hp x.val).1

namespace RegularTypeClass

/-- The scalar on the inducing space is the central character of its
compact induction on every nonzero field element. -/
theorem induction_scalar_iff (x : RegularTypeClass π hπ m) (hp : ¬ 3 ∣ m)
    (u : Fˣ) (z : ℂˣ) : (induction x hp).val.ScalarAt u z ↔ central x u = z := by
  obtain ⟨A,hA,_⟩ := x.property
  have hs : (induction x hp).val.ScalarAt u (central x u) := by
    intro R hR v
    obtain ⟨e⟩ := (isInduced_iff_equiv _).mp ((induction_spec x hp hA).induced R hR)
    have aux (w : space (K F) A.rep) :
        rep (K F) A.rep (scalars F u) w = (central x u : ℂ) • w := by
      apply Subtype.ext
      funext g
      rw [rep_apply,show g * scalars F u = (scalarK F u).val * g from
        Units.ext (Algebra.commutes (u:F) g.val).symm,w.property.1]
      exact central_action x hA u _
    apply e.toLinearEquiv.injective
    rw [map_smul]
    exact (e.toIntertwiningMap.isIntertwining _ _ _ _).trans (aux (e.toLinearEquiv v))
  constructor
  · intro h
    obtain ⟨R,hR⟩ := Auto.cls_surjective (induction x hp).val
    letI := PlaneEigenvector.nontrivial_of_irreducible R.rep R.superc.irreducible
    obtain ⟨v,hv⟩ := exists_ne (0 : R.space)
    exact Units.ext (smul_left_injective ℂ hv ((hs R hR v).symm.trans (h R hR v)))
  · rintro rfl
    exact hs

private def swanTwist (hp : ¬ 3 ∣ m) (ν : ContinuousQuasiChar F)
    (hu : ∀ u ∈ unitGroup F, ν u = 1) :
    {a : AutoClass F // a.swan = m} ≃ {a : AutoClass F // a.swan = m} where
  toFun a := ⟨a.val.twist ν, (a.val.prime_swan_unramified (by rwa [a.property])
    (ringChar.eq _ 3) ν hu).trans a.property⟩
  invFun a := ⟨a.val.twist ν⁻¹, (a.val.prime_swan_unramified (by rwa [a.property])
    (ringChar.eq _ 3) ν⁻¹ (by
      intro u h
      change (ν u)⁻¹ = 1
      rw [hu u h,inv_one])).trans a.property⟩
  left_inv a := Subtype.ext (a.val.twist_cancel ν)
  right_inv a := Subtype.ext (by
    change (a.val.twist ν⁻¹).twist ν = a.val
    have hi : ν⁻¹⁻¹ = ν := ContinuousMonoidHom.ext fun x => inv_inv (ν x)
    simpa only [hi] using a.val.twist_cancel ν⁻¹)

/-- In particular each prescribed scalar gives the same positive count.
Normalization here is used to count the fibre only. -/
theorem central_count (π : Fˣ) (hπ : ord F (π:F) = 1) (hp : ¬ 3 ∣ m) (z : ℂˣ) :
    Nat.card {x : RegularTypeClass π hπ m // central x π = z} =
      3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  obtain ⟨ν,hu,hv⟩ := RegularWeight.unramified_cube π hπ z
  let e := (inductionEquiv π hπ m hp).trans (swanTwist hp ν hu)
  let P := fun a : {a : AutoClass F // a.swan = m} => a.val.ScalarAt π 1
  have he (x : RegularTypeClass π hπ m) : central x π = z ↔ P (e x) := by
    change _ ↔ ((induction x hp).val.twist ν).ScalarAt π 1
    rw [scalarAt_twist_iff,hv,inv_inv,mul_one,induction_scalar_iff]
  let f : Subtype P ≃ NormalizedAuto π m :=
    { toFun := fun a => ⟨a.val.val,a.val.property,by
        simpa only [P,AutoClass.ScalarAt,Units.val_one,one_smul] using a.property⟩
      invFun := fun a => ⟨⟨a.val,a.property.1⟩,by
        simpa only [P,AutoClass.ScalarAt,Units.val_one,one_smul] using a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (by simp [h])
  exact (Nat.card_congr ((e.subtypeEquiv he).trans f)).trans
    (automorphic_normalized_count π hπ m hm hp)

end RegularTypeClass

end
end GL3LLC.CloseFields.Proximity
