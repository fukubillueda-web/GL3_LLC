import GL3LLC.LocalCompactNormalization
import GL3LLC.LocalWildOrder
import GL3LLC.LocalPrimitiveTorus
import GL3LLC.LocalJordanResidue
import GL3LLC.LocalEllipticTable
import GL3LLC.LocalGJCompact
import GL3LLC.LocalUnramCharacters
import GL3LLC.LocalSkewTable
import GL3LLC.LocalUnramExtension
import GL3LLC.LocalUnramNormalization

/-!
# Local inputs for the finite unramified type

We separate the compact-induction coefficient from finite character tables
and the last-layer data. The groups on the two sides are the actual
truncated matrix group and unit quotient. None of the type inputs involves
an epsilon factor or a comparison of Gauss sums.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram

open RankThree LocalWeil ArtinTraceCharacter
open scoped Classical

noncomputable section

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]

def torusCharacter (χ : LocalQuasiCharData L) (t : Torus L χ) : ℂ :=
  (quasiCharOnUnitQuotient χ t : ℂ)⁻¹

theorem torus_gauss (χ : LocalQuasiCharData L) (φ : LocalAddCharData L)
    (Γ : AdmissibleGamma L χ φ) :
    ∑ t, torusPhase L χ φ Γ t * torusCharacter L χ t = finiteGaussSum χ φ Γ := by
  unfold finiteGaussSum
  apply Finset.sum_congr rfl
  intro t _
  let u := (unitFiltrationQuotientMk_surjective L (Nat.zero_le χ.conductor) t).choose
  have hu : unitFiltrationQuotientMk L (Nat.zero_le χ.conductor) u = t :=
    (unitFiltrationQuotientMk_surjective L (Nat.zero_le χ.conductor) t).choose_spec
  change (φ.character (((u : Lˣ):L) / (Γ.val : L)):ℂ) * torusCharacter L χ t = _
  rw [← hu, finiteGaussSummand_mk, torusCharacter, quasiCharOnUnitQuotient_mk]
  rfl

variable (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)

abbrev compact (θ : Reg F L) :=
  (BH.naive F (unramifiedPair F L hdeg hres θ).parameter).val

theorem compact_twist (ξ : Reg F L) (ν : ContinuousQuasiChar F) :
    compact F L hdeg hres (twisted F L ξ ν) = (compact F L hdeg hres ξ).twist ν :=
  LocalPair.naive_twist (unramifiedPair F L hdeg hres ξ) ν
    (unramifiedPair F L hdeg hres (twisted F L ξ ν)).adm

namespace ClassicalType

variable (θ : Reg F L) (hθ : Minimal F L θ) (ν : ContinuousQuasiChar F)

local notation "r₀" => LocalQuasiCharData.conductor (data F L θ)
local notation "χ₀" => data F L (twisted F L θ ν)
local notation "M₀" => LocalQuasiCharData.conductor χ₀
local notation "d₀" => LocalQuasiCharData.conductor (canonicalLocalQuasiCharData F ν)

section
variable {G H : Type} [Group G] [Group H] (p : G →* H) (δ : G →* ℂ)
  (V : FDRep ℂ H)

/-- Inflate the contragredient and multiply by the inverse determinant character. -/
def inflateDual : Representation ℂ G (Module.Dual ℂ V) where
  toFun g := δ g • (Representation.dual V.ρ) (p g)
  map_one' := by rw [map_one,map_one,map_one,one_smul]
  map_mul' := by
    intro g h
    rw [map_mul,map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem trace_inflate (g : G) :
    (FDRep.of (inflateDual p δ V)).character g = δ g * V.character (p g)⁻¹ := by
  change LinearMap.trace ℂ _ (δ g • (Representation.dual V.ρ) (p g)) = _
  rw [map_smul,smul_eq_mul]
  exact congrArg (δ g * ·) (FDRep.char_dual V (p g))

theorem inflate_irreducible (hp : Function.Surjective p)
    (hi : Representation.IsIrreducible (Representation.dual V.ρ)) :
    Representation.IsIrreducible (inflateDual p δ V) := by
  let e : Subrepresentation (inflateDual p δ V) ≃o
      Subrepresentation (Representation.dual V.ρ) := {
    toFun := fun A => ⟨A.toSubmodule,by
      intro h v hv
      obtain ⟨g,rfl⟩ := hp h
      have ht : δ g • (Representation.dual V.ρ) (p g) v ∈ A.toSubmodule :=
        A.apply_mem_toSubmodule g hv
      have hz : δ g ≠ 0 := ((Group.isUnit g).map δ).ne_zero
      simpa only [inv_smul_smul₀ hz] using A.toSubmodule.smul_mem (δ g)⁻¹ ht⟩
    invFun := fun B => ⟨B.toSubmodule,by
      intro g v hv
      exact B.toSubmodule.smul_mem (δ g) (B.apply_mem_toSubmodule (p g) hv)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by rfl }
  exact e.isSimpleOrder_iff.mpr hi

end

section
open GodementJacquet

variable (a : AutoClass F) (ν : ContinuousQuasiChar F) {M : ℕ}
  (hm : 0 < M) (hd : (canonicalLocalQuasiCharData F ν).conductor ≤ M)

theorem det_reduction (k : K F) :
    Skew.determinant F M hm ν hd (reduce F M k) =
      (ν (Matrix.GeneralLinearGroup.det (includeK F k)):ℂ)⁻¹ := by
  have h : DVR.red F M (Matrix.GeneralLinearGroup.det k).val = (reduce F M k).val.det :=
    (DVR.red F M).map_det k.val
  have h' : ((unitGroupMulEquivRingOfIntegers F).symm (Matrix.GeneralLinearGroup.det k)).val =
      Matrix.GeneralLinearGroup.det (includeK F k) := by
    apply Units.ext
    exact (ringOfIntegers F).subtype.map_det k.val
  rw [Skew.determinant_red F M hm ν hd _ _ h,Skew.unitValue,h']

include hm hd in
theorem twist_coefficient (f : Group3 F → ℂ) (hf : IsCoefficient F a.out.rep f) :
    IsCoefficient F (a.twist ν).out.rep
      (fun g => (ν (Matrix.GeneralLinearGroup.det g):ℂ) * f g) := by
  have hcls : (a.twist ν).out.cls = (a.out.twist ν).cls := by
    rw [Auto.cls_twist,show (a.twist ν).out.cls = a.twist ν from Quotient.out_eq _,
      show a.out.cls = a from Quotient.out_eq _]
  obtain ⟨e⟩ := (Auto.cls_eq_iff _ _).mp hcls
  obtain ⟨v,l,he,K,hK,hl⟩ := hf
  let v' := e.toLinearEquiv.symm v
  let l' := l.comp e.toLinearEquiv.toLinearMap
  have ht (g : Group3 F) (w : (a.twist ν).out.space) :
      l' ((a.twist ν).out.rep g w) =
        (ν (Matrix.GeneralLinearGroup.det g):ℂ) * l (a.out.rep g (e.toLinearEquiv w)) := by
    have hw : e.toLinearEquiv ((a.twist ν).out.rep g w) =
        twist F a.out.rep ν g (e.toLinearEquiv w) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap _ _
    change l (e.toLinearEquiv _) = _
    rw [hw,twist_apply,map_smul,smul_eq_mul]
  refine ⟨v',l',?_,K ⊓ Compact.kernel F M,hK.inter (Compact.kernel_open F hm),?_⟩
  · intro g
    dsimp only
    rw [ht,he,show e.toLinearEquiv v' = v from e.toLinearEquiv.apply_symm_apply _]
  · intro g hg w
    rw [ht,hl g hg.1]
    have hv : (ν (Matrix.GeneralLinearGroup.det g):ℂ) = 1 := by
      obtain ⟨k,hk,rfl⟩ := hg.2
      apply inv_eq_one.mp
      rw [← det_reduction F ν hm hd,MonoidHom.mem_ker.mp hk,map_one]
    rw [hv,one_mul]
    rfl

/-- Transport the coefficient through the determinant twist. The same
proof works for every finite type on a smaller quotient. -/
theorem twist_compact {r : ℕ} (hr : r ≤ M) (χ : GM F r → ℂ)
    (h : CompactCoefficient F a χ) :
    CompactCoefficient F (a.twist ν) (fun g =>
      Skew.determinant F M hm ν hd g * χ (Skew.reduction F M r hr g)) := by
  obtain ⟨n,f,hf,hs,hc⟩ := h
  refine ⟨n,fun i g => (ν (Matrix.GeneralLinearGroup.det g):ℂ) * f i g,
    fun i => twist_coefficient F a ν hm hd _ (hf i),?_,?_⟩
  · intro g hg
    rw [← Finset.mul_sum] at hg
    exact hs g (right_ne_zero_of_mul hg)
  · intro k
    dsimp only
    rw [← Finset.mul_sum,hc,map_inv,map_inv,Units.val_inv_eq_inv_val,det_reduction]
    rfl

end

/-- The untwisted finite type of the minimal pair. It is independent
of the twisting character. At positive depth it includes the
wild extension on the inducing subgroup. -/
structure Construction (F L : Type) [Field F] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra F L] [ValuativeExtension F L] (r : ℕ) where
  rho : FDRep ℂ (GM F r)
  irreducible : Representation.IsIrreducible (Representation.dual rho.ρ)
  residue_rank : r = 1 → (Module.finrank ℂ rho:ℂ) =
    ((residueCard F:ℂ)-1)^2 * ((residueCard F:ℂ)+1)
  wild : 1 < r → Wild.Extension F L r

/-- Green at level one, AOPS §5.2 otherwise. Strong primitivity and
the trivial Galois stabilizer on the actual unit quotient are hypotheses. -/
axiom finite_construction (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)
    (θ : Reg F L) (hθ : Minimal F L θ)
    (hprim : Primitive F L (data F L θ)) :
    Construction F L (data F L θ).conductor

def construction (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)
    (θ : Reg F L) (hθ : Minimal F L θ) :
    Construction F L (data F L θ).conductor :=
  finite_construction F L hdeg hres θ hθ (primitive F L (by
    rw [finrank_eq_ramificationIndex_mul_residueDegree,hres] at hdeg
    omega) θ hθ)

local notation "C₀" => construction F L hdeg hres θ hθ
local notation "ρ₀" => Construction.rho C₀

include hdeg hres hθ in
theorem levels : 0 < M₀ ∧ r₀ ≤ M₀ ∧ d₀ ≤ M₀ := by
  have he : ramificationIndex F L = 1 := by
    rw [finrank_eq_ramificationIndex_mul_residueDegree,hres] at hdeg
    omega
  have h := conductor_max F L he θ hθ ν
  have hr := regular_conductor_pos F L hdeg (data F L θ) θ.property
  omega

local notation "lv" => levels F L hdeg hres θ hθ ν
local notation "red₀" => Skew.reduction F M₀ r₀ (And.left (And.right lv))
local notation "δ₀" => Skew.determinant F M₀ (And.left lv) ν (And.right (And.right lv))

def dualType := FDRep.of (inflateDual red₀ δ₀ ρ₀)
local notation "V₀" => dualType F L hdeg hres θ hθ ν

theorem dual_irreducible : Representation.IsIrreducible (FDRep.ρ V₀) :=
  inflate_irreducible red₀ δ₀ ρ₀
    (TypeDegree.reduction_onto F M₀ r₀
      (regular_conductor_pos F L hdeg (data F L θ) θ.property) _)
    (Construction.irreducible C₀)

def trace := FDRep.character V₀

local notation "f₀" => trace F L hdeg hres θ hθ ν

open CubicInductionConstant

/-- With equal conductors, use the original type and the original
unit character on the common quotient before inserting the twist. -/
def unDual := FDRep.of (inflateDual red₀ 1 ρ₀)

local notation "U₀" => unDual F L hdeg hres θ hθ ν
local notation "u₀" => FDRep.character U₀

def originalTorus (t : Torus L χ₀) :=
  Skew.inverse L M₀ (And.left lv) θ.val (And.left (And.right lv))
    (Skew.torus L χ₀ (And.left lv) t)

local notation "b₀" => originalTorus F L hdeg hres θ hθ ν

/-- The regular torus character in Green's table at level one and
AOPS10, Theorem 5.9 at higher levels. In degree three the sign is +1.
The input is pointwise on multiplication matrices. -/
axiom original_values (hm : M₀ = r₀) (h : 0 < M₀)
    (g : L ≃ₐ[F] L) (he : ramificationIndex F L = 1) (hg : g ≠ 1) :
    EllipticCoord.values F L g hdeg hres he hg χ₀ h u₀ b₀

/-- Steinberg, *The representations of GL(3,q), GL(4,q), PGL(3,q)
and PGL(4,q)*, p. 230. Values off the regular cubic torus. -/
axiom original_green (hr : r₀ = 1) (hm : M₀ = 1) :
    Residue.offElliptic F L χ₀ hm u₀ b₀

/-- The Green row in the contragredient convention of §7. The auxiliary
quotient χ has the same level as θ. No inducing construction occurs in
this test on a finite representation. -/
def GreenRow (V : FDRep ℂ (GM F r₀)) (χ : LocalQuasiCharData L)
    (hm : χ.conductor = 1) (hr : r₀ = 1) : Prop :=
  let h : 0 < χ.conductor := by omega
  let le : r₀ ≤ χ.conductor := by omega
  let f := (FDRep.of (inflateDual (Skew.reduction F χ.conductor r₀ le) 1 V)).character
  let b := fun t => Skew.inverse L χ.conductor h θ.val le (Skew.torus L χ h t)
  Residue.offElliptic F L χ hm f b ∧
  ∀ (g : L ≃ₐ[F] L) (he : ramificationIndex F L = 1) (hg : g ≠ 1),
    EllipticCoord.values F L g hdeg hres he hg χ h f b

/-- Green's character prescription (Steinberg, p. 230) and BH05I
(2.2.1). A level-one type having this row gives the depth-zero compact
induction. This input does not refer to finite_construction. -/
axiom bh_level_one (hr : r₀ = 1) (π : Fˣ) (hπ : ord F (π:F) = 1)
    (V : FDRep ℂ (GM F r₀))
    (hgreen : GreenRow F L hdeg hres θ V (data F L θ) hr hr) :
    Nonempty (Representation.Equiv (compact F L hdeg hres θ).out.rep
      (Compact.rep (Compact.pull (Compact.project F π hπ r₀)
        (Compact.extend F π hπ (θ.val (baseUnit F L π))) V.ρ)))

/-- The two parts of the finite character table identify the type at
level one. The only twist used to read those entries is the identity. -/
theorem green_row (hr : r₀ = 1) :
    GreenRow F L hdeg hres θ ρ₀ (data F L θ) hr hr := by
  have eq : twisted F L θ 1 = θ := by
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro u
    change θ.val u * (1 : ContinuousQuasiChar F) (Units.map (Algebra.norm F) u) = θ.val u
    exact mul_one _
  have hm : (data F L (twisted F L θ 1)).conductor = 1 := by rw [eq,hr]
  have hv : GreenRow F L hdeg hres θ ρ₀ (data F L (twisted F L θ 1)) hm hr :=
    ⟨original_green F L hdeg hres θ hθ 1 hr hm,
      original_values F L hdeg hres θ hθ 1 (hm.trans hr.symm) (by omega)⟩
  revert hm
  rw [eq]
  exact fun _ h => h

/-- AOPS10 §5.2, (5.3), Lemmas 5.5–6, (5.7)–(5.8).
Only the finite construction, including the restriction to J¹.
The wild extension here is the one in finite_construction, with the
Teichmüller part removed. There is no determinant hypothesis. -/
axiom finite_induction (hr : 1 < r₀) :
    let E := Construction.wild C₀ hr
    Compact.IntegralFrame F L E.frame hdeg hres ∧
    ∃ μ : Wild.J F L E.frame →* ℂˣ, Compact.Tame F L hr E.frame θ.val μ ∧
      Compact.Simple F L hr E.frame θ.val
        ((Compact.restore F L E.frame μ E.κ).comp (Compact.Jone F L hr E.frame).subtype) ∧
      Nonempty (Representation.Equiv (FDRep.ρ ρ₀)
        (Compact.rep (Compact.restore F L E.frame μ E.κ)))

/-- BH05I §2.3, Lemmas 1–3 and the definition before Proposition 2.3,
specialized to a minimal unramified cubic pair. Here E₀ = L and the
centralizer Lˣ lies inside the inducing group. The wild extension is
specified by its simple restriction, scalar uniformizer and determinant.
The output uses only the smaller subgroup, with the BH tame character.
It is independent of the AOPS construction and the finite G_r-type. -/
axiom bh_positive (hm : Minimal F L θ) (hr : 1 < r₀) (π : Fˣ) (hπ : ord F (π:F) = 1)
    (D : Skew.Frame (R F r₀) (R L r₀)) (hD : Compact.IntegralFrame F L D hdeg hres)
    (κ : FDRep ℂ (Wild.J F L D))
    (hs : Compact.Simple F L hr D θ.val (κ.ρ.comp (Compact.Jone F L hr D).subtype))
    (hu : ∃ x : Compact.pre (Compact.project F π hπ r₀) (Wild.J F L D),
      x.val = scalar F π ∧ (Compact.fullWild F L D κ π hπ).ρ x = 1)
    (hd : ∃ n : ℕ, determinantCharacter (Compact.fullWild F L D κ π hπ) ^
      (residueCharacteristic F ^ n) = 1) :
    ∃ ν₀ : Wild.J F L D →* ℂˣ, Compact.Tame F L hr D θ.val ν₀ ∧
      Nonempty (Representation.Equiv (compact F L hdeg hres θ).out.rep
        (Compact.rep (Compact.small (Compact.project F π hπ r₀)
          (Compact.extend F π hπ (θ.val (baseUnit F L π))) (Compact.restore F L D ν₀ κ))))

/-- Positive depth. In particular this argument uses no depth-zero
comparison and no compact-induction formula for the large subgroup. -/
theorem positive_induction (hr : 1 < r₀)
    (hw : Wild.Normalized F L (Construction.wild C₀ hr))
    (π : Fˣ) (hπ : ord F (π:F) = 1) :
    Nonempty (Representation.Equiv (compact F L hdeg hres θ).out.rep
      (Compact.rep (Compact.pull (Compact.project F π hπ r₀)
        (Compact.extend F π hπ (θ.val (baseUnit F L π))) (FDRep.ρ ρ₀)))) := by
  have hp := regular_conductor_pos F L hdeg (data F L θ) θ.property
  let E := Construction.wild C₀ hr
  obtain ⟨hD,μ,ht,hs,⟨i⟩⟩ := finite_induction F L hdeg hres θ hθ hr
  rw [Compact.strip F L hr E.frame θ.val μ E.κ ht] at hs
  let c := θ.val (baseUnit F L π)
  obtain ⟨x,hx,hu,_⟩ := Compact.scalar_action F L E.frame μ E.κ π hπ c
  have hd := Compact.determinant_lift F L E.frame E.κ π hπ hw
  obtain ⟨ν₀,ht',⟨e⟩⟩ := bh_positive F L hdeg hres θ hθ hr π hπ E.frame hD E.κ
    hs ⟨x,hx,hu⟩ hd
  have eq := Compact.tame_unique F L hr E.frame θ.val μ hdeg hres hD ht ht'
  subst ν₀
  let P := Compact.project F π hπ r₀
  let Z := Compact.extend F π hπ c
  let t := Compact.transitive P Z (Compact.restore F L E.frame μ E.κ)
    (Compact.project_surj F π hπ hp)
  exact ⟨(e.trans t.symm).trans (Compact.repCongr (Compact.pullCongr P Z i.symm))⟩

theorem normalized_induction
    (hw : ∀ hr, Wild.Normalized F L (Construction.wild C₀ hr))
    (π : Fˣ) (hπ : ord F (π:F) = 1) :
    Nonempty (Representation.Equiv (compact F L hdeg hres θ).out.rep
      (Compact.rep (Compact.pull (Compact.project F π hπ r₀)
        (Compact.extend F π hπ (θ.val (baseUnit F L π))) (FDRep.ρ ρ₀)))) := by
  have hp := regular_conductor_pos F L hdeg (data F L θ) θ.property
  by_cases hr : 1 < r₀
  · exact positive_induction F L hdeg hres θ hθ hr (hw hr) π hπ
  · exact bh_level_one F L hdeg hres θ (by omega) π hπ ρ₀
      (green_row F L hdeg hres θ hθ (by omega))

/-- §7, the untwisted comparison for each scalar uniformizer. The
isomorphism still records the scalar θ(π), before passage to Model. -/
theorem compact_induction
    (π : Fˣ) (hπ : ord F (π:F) = 1) :
    Nonempty (Representation.Equiv (compact F L hdeg hres θ).out.rep
      (Compact.rep (Compact.pull (Compact.project F π hπ r₀)
        (Compact.extend F π hπ (θ.val (baseUnit F L π))) (FDRep.ρ ρ₀)))) := by
  exact normalized_induction F L hdeg hres θ hθ (fun hr => Wild.normalized F L _ hres hr) π hπ

/-- The normalized compact model used in the coefficient computation. -/
theorem normalized_model
    (hw : ∀ hr, Wild.Normalized F L (Construction.wild C₀ hr)) :
    Model F (compact F L hdeg hres θ) (FDRep.of (Representation.dual (FDRep.ρ ρ₀))) := by
  obtain ⟨p,hp⟩ := exists_ord_eq F 1
  have h : p ≠ 0 := by
    intro hz
    simp [hz] at hp
  let π := Units.mk0 p h
  have hπ : ord F (π:F) = 1 := hp
  obtain ⟨e⟩ := normalized_induction F L hdeg hres θ hθ hw π hπ
  exact Compact.of_inflated F π hπ (V := ρ₀) (c := θ.val (baseUnit F L π)) e

theorem compact_normalized
    (hw : ∀ hr, Wild.Normalized F L (Construction.wild C₀ hr)) :
    CompactCoefficient F ((compact F L hdeg hres θ).twist ν) f₀ := by
  have hc := (normalized_model F L hdeg hres θ hθ hw).coefficient
    (regular_conductor_pos F L hdeg (data F L θ) θ.property)
  have ht := twist_compact F _ ν (And.left lv) (And.right (And.right lv))
    (And.left (And.right lv)) _ hc
  have e : f₀ = fun g => δ₀ g *
      (FDRep.of (Representation.dual (FDRep.ρ ρ₀))).character (red₀ g) := by
    funext g
    rw [trace,dualType,trace_inflate,FDRep.char_dual]
  rw [e]
  exact ht

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L] in
private theorem generator_exists (hdeg : Module.finrank F L = 3) :
    ∃ g : L ≃ₐ[F] L, g ≠ 1 := by
  letI : Nontrivial (L ≃ₐ[F] L) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [IsGalois.card_aut_eq_finrank,hdeg]; decide)
  exact exists_ne 1

/-- The dimension of an induced representation is the subgroup index
times its inducing degree. The latter is one at even level and q³ at
odd level by AOPS10, Lemma 5.5 and the extension in §5.2. -/
axiom induced_basis (hr : 1 < r₀) (g : L ≃ₐ[F] L) (he : ramificationIndex F L = 1)
    (hg : g ≠ 1) :
    Nonempty (Module.Basis
      ((GM F r₀ ⧸ TypeDegree.inducing F L r₀ (Skew.frame F L (r₀/2) g hdeg hres he hg)) ×
        Fin ((residueCard F)^(3*((r₀+1)/2-r₀/2)))) ℂ ρ₀)

theorem original_degree : (Module.finrank ℂ ρ₀:ℂ) = dimension (residueCard F) r₀ := by
  have hr : 0 < r₀ := regular_conductor_pos F L hdeg (data F L θ) θ.property
  by_cases h : r₀ = 1
  · rw [Construction.residue_rank C₀ h,dimension,h]
    norm_num
    ring
  have he : ramificationIndex F L = 1 := by
    rw [finrank_eq_ramificationIndex_mul_residueDegree,hres] at hdeg
    omega
  obtain ⟨g,hg⟩ := generator_exists F L hdeg
  have h' : 1 < r₀ := by omega
  obtain ⟨b⟩ := induced_basis F L hdeg hres θ hθ h' g he hg
  rw [Module.finrank_eq_card_basis b,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,← Nat.card_eq_fintype_card]
  exact TypeDegree.count F L hres r₀ h' (Skew.frame F L (r₀/2) g hdeg hres he hg)

theorem degree : (Module.finrank ℂ V₀:ℂ) = dimension (residueCard F) r₀ := by
  change (Module.finrank ℂ (Module.Dual ℂ ρ₀):ℂ) = _
  rw [Subspace.dual_finrank_eq,original_degree F L hdeg hres θ hθ]

theorem trace_degree : f₀ 1 = dimension (residueCard F) r₀ := by
  rw [trace, FDRep.char_one, degree F L hdeg hres θ hθ ν]

theorem compact_trace :
    f₀ 1 = dimension (residueCard F) r₀ ∧
    CompactCoefficient F ((compact F L hdeg hres θ).twist ν) f₀ := by
  refine ⟨trace_degree F L hdeg hres θ hθ ν,compact_normalized F L hdeg hres θ hθ ν ?_⟩
  intro hr
  exact Wild.normalized F L _ hres hr

variable (he : ramificationIndex F L = 1) (π : Fˣ) (hπ : ord F (π:F) = 1)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

local notation "P₀" => matrixPhase F M₀ π ψ
local notation "p₀" => torusPhase L χ₀ (traceAddCharData F L ψ)
  (denominator F L he π hπ χ₀ ψ hψ)
local notation "t₀" => torusCharacter L χ₀

/-- Actual torus phase and last layer, with the uniformizer of F
viewed in L and the additive character pulled back by the field trace. -/
def torus_layer (hM : 1 < M₀) : Layer (ResidueField L) (Torus L χ₀) p₀ :=
  Top.torusLayer L χ₀ hM (baseUnit F L π) (by
    change ord L (algebraMap F L (π:F)) = 1
    rw [ord_algebraMap, he, one_nsmul, hπ])
    (traceAddCharData F L ψ) ((trace_conductor F L he ψ).trans hψ)
    (denominator F L he π hπ χ₀ ψ hψ) rfl

theorem trace_twist (g : GM F M₀) : f₀ g = δ₀ g * u₀ g := by
  rw [trace,dualType,unDual,trace_inflate,trace_inflate,MonoidHom.one_apply,one_mul]

section
variable (g : L ≃ₐ[F] L) (hg : g ≠ 1) (h : 0 < (data F L (twisted F L θ ν)).conductor)

local notation "D₁" => Skew.frame F L M₀ g hdeg hres he hg
local notation "ι₁" => Skew.torus L χ₀ h
local notation "σ₁" => DVR.sigma F L M₀ g
local notation "s₁" => EllipticCoord.act F L g χ₀ h
local notation "e₁" => EllipticCoord.embed F L g hdeg hres he hg χ₀ h

include h

theorem det_embed (t : Torus L χ₀) :
    Skew.baseMap F L M₀ he (e₁ t).val.det =
      (ι₁ t).val * σ₁ (ι₁ t).val * σ₁ (σ₁ (ι₁ t).val) := by
  change (D₁).i ((D₁).embed (ι₁ t)).val.det = _
  rw [← Skew.Frame.det,Skew.Frame.split_embed,Skew.diag,Matrix.det_fin_three]
  simp
  rfl

theorem det_act (t : Torus L χ₀) : δ₀ (e₁ (s₁ t)) = δ₀ (e₁ t) := by
  apply congrArg (Skew.inverse F M₀ (And.left lv) ν (And.right (And.right lv)))
  apply Units.ext
  apply Skew.base_injective F L M₀ he
  change Skew.baseMap F L M₀ he (e₁ (s₁ t)).val.det =
      Skew.baseMap F L M₀ he (e₁ t).val.det
  rw [det_embed F L hdeg hres θ ν he g hg h,det_embed F L hdeg hres θ ν he g hg h,EllipticCoord.act_val,Skew.cube₁ F L M₀ g hdeg]
  ring

set_option maxHeartbeats 1200000 in
theorem torus_twist (t : Torus L χ₀) : t₀ t = δ₀ (e₁ t) * b₀ t := by
  letI := ringOfIntegers_moduleFinite F L
  letI := ringOfIntegers_isIntegralClosure F L
  obtain ⟨u,rfl⟩ := unitFiltrationQuotientMk_surjective L (Nat.zero_le M₀) t
  let v := unitGroupMulEquivRingOfIntegers L u
  let w := Units.map (Algebra.intNorm (ringOfIntegers F) (ringOfIntegers L)) v
  let a := (unitGroupMulEquivRingOfIntegers F).symm w
  have hw : Units.map (Algebra.norm F) u.val = a.val := by
    apply Units.ext
    exact (coe_integralNorm F L v.val).symm
  have hv := Skew.torus_mk L χ₀ h u
  have hd : DVR.red F M₀ w =
      (e₁ (unitFiltrationQuotientMk L (Nat.zero_le M₀) u)).val.det := by
    apply Skew.base_injective F L M₀ he
    rw [det_embed F L hdeg hres θ ν he g hg h,hv,Skew.base_red]
    change DVR.red L M₀ (algebraMap (ringOfIntegers F) (ringOfIntegers L)
      (integralNorm F L v)) = _
    rw [Skew.norm_form F L g hdeg hg,map_mul,map_mul,DVR.sigma_red,DVR.sigma_red]
    rfl
  rw [Skew.determinant_red F M₀ h ν _ w _ hd,originalTorus,
    Skew.inverse_red L M₀ h θ.val _ v _ hv.symm,torusCharacter,quasiCharOnUnitQuotient_mk]
  change ((θ.val u.val * ν (Units.map (Algebra.norm F) u.val) : ℂˣ) : ℂ)⁻¹ =
    (ν a.val:ℂ)⁻¹ * (θ.val ((unitGroupMulEquivRingOfIntegers L).symm v).val:ℂ)⁻¹
  rw [hw,show (unitGroupMulEquivRingOfIntegers L).symm v = u from MulEquiv.symm_apply_apply _ _,
    Units.val_mul,mul_inv,mul_comm]

end

theorem regular_values (hm : M₀ = r₀) (h : 0 < M₀)
    (g : L ≃ₐ[F] L) (he : ramificationIndex F L = 1) (hg : g ≠ 1) :
    EllipticCoord.values F L g hdeg hres he hg χ₀ h f₀ t₀ := by
  intro t ht
  have hv := original_values F L hdeg hres θ hθ ν hm h g he hg t ht
  have et := torus_twist F L hdeg hres θ hθ ν he g hg h
  have ea := det_act F L hdeg hres θ hθ ν he g hg h
  rw [trace_twist,hv,et,et,et,ea,ea,ea,mul_add,mul_add]
  rfl

section
local notation "k" => ResidueField F
local instance : Fintype (ResidueField F) := residueFieldFintype F

private theorem scalar_det {x y : Jordan.GLk k} (a : kˣ) (hx : x.val.det = 1)
    (hy : IsConj (Jordan.sz a * x) y) : y.val.det = (a:k)^3 := by
  obtain ⟨z,rfl⟩ := isConj_iff.mp hy
  rw [Units.val_mul,Units.val_mul,Matrix.det_mul,Matrix.det_mul,
    Jordan.sz_val,Matrix.det_smul,hx,mul_one,mul_comm _ ((a:k)^Fintype.card (Fin 3)),
    mul_assoc,← Matrix.det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.det_one,mul_one]
  rfl

set_option maxHeartbeats 900000 in
include he in
private theorem scalar_torus (hm : M₀ = 1) (a : kˣ) (y : GM F M₀)
    (hd : (Residue.matrix F M₀ hm y).val.det = (a:k)^3) :
    t₀ (Residue.w F L χ₀ a) = δ₀ y * b₀ (Residue.w F L χ₀ a) := by
  obtain ⟨g,hg⟩ := generator_exists F L hdeg
  have h : 0 < M₀ := by omega
  rw [torus_twist F L hdeg hres θ hθ ν he g hg h]
  congr 1
  apply congrArg (Skew.inverse F M₀ h ν (And.right (And.right lv)))
  apply Units.ext
  let x := DVR.red F M₀ (teichmuller F (a:k))
  have hy : y.val.det = x^3 := by
    apply (Residue.rho F M₀ hm).injective
    rw [map_pow,show Residue.rho F M₀ hm x = (a:k) from
      (Residue.rho_red F M₀ hm _).trans (residueMap_teichmuller F _)]
    rw [← hd]
    exact (Residue.rho F M₀ hm).toRingHom.map_det y.val
  change (EllipticCoord.embed F L g hdeg hres he hg χ₀ h (Residue.w F L χ₀ a)).val.det =
    y.val.det
  apply Skew.base_injective F L M₀ he
  rw [det_embed F L hdeg hres θ ν he g hg h,Skew.torus_val,Residue.w_coord,
    ← Skew.base_red F L M₀ he,Skew.base_fixed,Skew.base_fixed,hy,map_pow,pow_succ,pow_two]

set_option maxHeartbeats 1100000 in
include he in
theorem green (hr : r₀ = 1) (hm : M₀ = 1) :
    Residue.offElliptic F L χ₀ hm f₀ t₀ := by
  intro y hy
  let z := Residue.matrix F M₀ hm y
  have ha (x : Jordan.GLk k) (hx : x.val.det = 1) :
      Jordan.primary (t₀ ∘ Residue.w F L χ₀) x z =
        δ₀ y * Jordan.primary (b₀ ∘ Residue.w F L χ₀) x z := by
    unfold Jordan.primary
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split
    · rename_i hc
      exact scalar_torus F L hdeg hres θ hθ ν he hm a y (scalar_det F a hx hc)
    · simp
  have hb (c : k) : (Jordan.block c).val.det = 1 := by
    simp [Jordan.block,Matrix.det_fin_three]
  rw [trace_twist,original_green F L hdeg hres θ hθ ν hr hm y hy, Jordan.green,Jordan.green,
    ha 1 (by simp),ha _ (hb 0),ha _ (hb 1)]
  ring

end

/-- Strong cuspidality for the dual of the **untwisted** type,
AOPS10, §5 and Theorem 5.10. -/
axiom original_weights (hm : M₀ = r₀) (h : 1 < M₀) :
    Nonempty (Weights (Top.matrixLayer F M₀ h π hπ ψ hψ) U₀
      (irreducibleResidue (ResidueField F)))

private theorem scalar_weight (h : 1 < M₀) :
    ∃ c : ResidueField F, ∀ X, δ₀ (Top.matrixShift F M₀ h π hπ X) =
      ((Top.matrixLayer F M₀ h π hπ ψ hψ).pair (c • 1) (Multiplicative.ofAdd X) : ℂ)⁻¹ := by
  have hν : d₀ ≤ M₀ := (levels F L hdeg hres θ hθ ν).2.2
  have he (X : Matrix3 (ResidueField F)) :
      δ₀ (Top.matrixShift F M₀ h π hπ X) =
        Skew.unitValue F ν (Top.unitLift F M₀ h π hπ X.trace) := by
    apply Skew.determinant_red
    rw [Top.det_shift,Top.unitLift_red]
  rcases hν.eq_or_lt with heq | hlt
  · obtain ⟨c,hc⟩ := Top.label F M₀ h π hπ ψ hψ ν heq
    refine ⟨c,fun X => ?_⟩
    rw [he,Skew.unitValue,hc _ _ (Top.unitLift_red F M₀ h π hπ X.trace)]
    change _ = (Top.character F M₀ h π hπ ψ (((c:ResidueField F) •
      (1:Matrix3 (ResidueField F))) * X).trace:ℂ)⁻¹
    rw [Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul]
  · refine ⟨0,fun X => ?_⟩
    have hx := Top.low_trivial F M₀ h π hπ (canonicalLocalQuasiCharData F ν) hlt X.trace
    change ν _ = 1 at hx
    rw [he,Skew.unitValue,hx,zero_smul,pair_zero,MonoidHom.one_apply]

set_option maxHeartbeats 900000 in
theorem strong_cuspidal (hm : M₀ = r₀) (h : 1 < M₀) :
    Nonempty (Weights (Top.matrixLayer F M₀ h π hπ ψ hψ) V₀
      (irreducibleResidue (ResidueField F))) := by
  obtain ⟨W⟩ := original_weights F L hdeg hres θ hθ ν π hπ ψ hψ hm h
  obtain ⟨c,hc⟩ := scalar_weight F L hdeg hres θ hθ ν π hπ ψ hψ h
  let A := Top.matrixLayer F M₀ h π hπ ψ hψ
  refine ⟨⟨W.I,W.basis,fun i => W.label i + c • 1,
    fun i => irreducible_translate _ (W.regular i) c,?_⟩⟩
  intro i X
  have hw := W.weight i X
  change (1 : GM F M₀ →* ℂ) (A.shift X) •
    (Representation.dual (FDRep.ρ ρ₀)) (red₀ (A.shift X)) (W.basis i) = _ at hw
  rw [MonoidHom.one_apply,one_smul] at hw
  change δ₀ (A.shift X) •
    (Representation.dual (FDRep.ρ ρ₀)) (red₀ (A.shift X)) (W.basis i) =
    (A.pair (W.label i + c • 1) (Multiplicative.ofAdd X) : ℂ)⁻¹ • W.basis i
  rw [hw,show δ₀ (A.shift X) = _ from hc X, A.additive,MonoidHom.mul_apply,
    Units.val_mul,mul_inv,mul_comm, mul_smul]
  rfl

theorem regular_table (hm : M₀ = r₀) (h : 0 < M₀) :
    Nonempty (RegularTable (P₀ 0) f₀ p₀ t₀ (EllipticCoord.regularMatrix F M₀ h)
      (EllipticCoord.regularTorus F L χ₀ h)) := by
  obtain ⟨g,hg⟩ := generator_exists F L hdeg
  exact ⟨EllipticCoord.table F L g hdeg hres he hg χ₀ h π hπ ψ hψ V₀ t₀
    (regular_values F L hdeg hres θ hθ ν hm h g he hg)⟩

private theorem residue_eq (M : ℕ) (hm : M = 1) (h : 0 < M) :
    (Residue.rho F M hm).toRingHom = Skew.residue F M h := by
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective F M x
  exact (Residue.rho_red F M hm x).trans (Skew.residue_red F M h x).symm

set_option maxHeartbeats 1600000 in
theorem cuspidal (hr : r₀ = 1) (hm : M₀ = 1) :
    (∃ E R, Nonempty (FieldTable (ResidueField F) (residueCard F) (P₀ 0) f₀ p₀ t₀ E R)) ∧
    ∃ (n : ℕ) (ρ : GM F M₀ →* Matrix (Fin n) (Fin n) ℂ),
      (∀ g, f₀ g = Matrix.trace (ρ g)) ∧ (∀ v, (∀ g, ρ g * v = v) → v = 0) := by
  have h : 0 < M₀ := by omega
  have heq := hm.trans hr.symm
  obtain ⟨D⟩ := regular_table F L hdeg hres θ hθ ν he π hπ ψ hψ heq h
  refine ⟨⟨_,_,Residue.field_table F L χ₀ hm hdeg he π hπ ψ hψ f₀ t₀ _ _ ?_ ?_ D
    (green F L hdeg hres θ hθ ν he hr hm)⟩,no_fixed_matrix V₀ (dual_irreducible F L hdeg hres θ hθ ν)
      (dimension_gt V₀ (residueCard F) (one_lt_residueCard F) ?_)⟩
  · intro g
    rw [EllipticCoord.mem_regularMatrix]
    change _ ↔ irreducibleResidue _ ((Residue.rho F M₀ hm).toRingHom.mapMatrix g.val)
    rw [residue_eq F M₀ hm h]
  · intro t
    rw [EllipticCoord.mem_regularTorus,Skew.torus_val]
    change _ ↔ nonscalarResidue (ResidueField F) (ResidueField L)
      ((Residue.rho L M₀ hm).toRingHom (Top.coordinate L χ₀ t))
    rw [residue_eq L M₀ hm h]
  · rw [degree F L hdeg hres θ hθ ν,hr]

private def relabel {X G : Type} [AddCommGroup X] [Group G] {P : G → ℂ}
    {A : Layer X G P} {χ : G → ℂ} {d d' : X} (B : Restriction A χ d)
    (e : d = d') : Restriction A χ d' where
  I := B.I
  finiteI := B.finiteI
  b := B.b
  coeff := B.coeff
  expand := by intro g u; rw [← e]; exact B.expand g u

set_option maxHeartbeats 1800000 in
theorem elliptic (hr : 1 < r₀) (hm : M₀ = r₀) (_hν : d₀ ≤ r₀) :
    Nonempty (RegularRestriction (ResidueField F) (ResidueField L)
      (Top.matrixLayer F M₀ (hm.symm ▸ hr) π hπ ψ hψ)
      (torus_layer F L θ ν he π hπ ψ hψ (hm.symm ▸ hr)) f₀ t₀) := by
  have h : 1 < M₀ := by omega
  have hp := primitive F L he (twisted F L θ ν) (Top.minimal_twist F L θ hθ ν hm)
  obtain ⟨D⟩ := regular_table F L hdeg hres θ hθ ν he π hπ ψ hψ hm (by omega)
  obtain ⟨W⟩ := strong_cuspidal F L hdeg hres θ hθ ν π hπ ψ hψ hm h
  have hb : ord L (baseUnit F L π:L) = 1 := by
    change ord L (algebraMap F L (π:F)) = 1
    rw [ord_algebraMap,he,one_nsmul,hπ]
  obtain ⟨a,ha,hns⟩ := hp.strong h π hπ hb ψ hψ
  let B := torusWeight L χ₀ h (baseUnit F L π) hb (traceAddCharData F L ψ)
    ((trace_conductor F L he ψ).trans hψ) (denominator F L he π hπ χ₀ ψ hψ) rfl a ha
  exact ⟨⟨0,relabel W.trace (zero_smul _ _).symm,relabel B (map_zero _).symm,
    W.regular,fun _ => hns,D⟩⟩

/-- Classical finite type in a specified basis of the cubic algebra.
The inducing group is the actual product of its embedded unit group
and the congruence group of depth ⌊r/2⌋. The coset block action is the
definition of induction followed by inflation of the untwisted dual.

At positive depth the input is the action of the center, the defining
one-dimensional character for even r, and the principal Heisenberg
restriction for odd r, as in AOPS10, Lemma 5.5 and Theorems 5.9–5.10.
At level one only the central action and inflation of the cuspidal
representation are used. The basis and multiplication hypotheses are
proved by integral descent in the application below. -/
axiom original_model (C : Skew.Chart F L r₀ M₀)
    (e : (Fin 3 → R F M₀) → R L M₀) (hb : Function.Bijective e)
    (hl : ∀ x y a, e (x+a • y) = e x + C.D.i a * e y)
    (ht : ∀ t x, e (Matrix.mulVec (C.D.mult t) x) = t * e x) :
    Nonempty (C.Realization (Skew.inverse L M₀ C.pos θ.val C.hm.le)
      1 U₀)

set_option maxHeartbeats 1700000 in
/-- Twisting multiplies each block of the coset action by the same
scalar. The principal restriction of the inducing type is unchanged. -/
theorem inducing_model (C : Skew.Chart F L r₀ M₀) (hν : d₀ ≤ M₀)
    (e : (Fin 3 → R F M₀) → R L M₀) (hb : Function.Bijective e)
    (hl : ∀ x y a, e (x+a • y) = e x + C.D.i a * e y)
    (ht : ∀ t x, e (Matrix.mulVec (C.D.mult t) x) = t * e x) :
    Nonempty (C.Realization (Skew.inverse L M₀ C.pos θ.val C.hm.le)
      (Skew.determinant F M₀ C.pos ν hν) V₀) := by
  obtain ⟨B⟩ := original_model F L hdeg hres θ hθ ν C e hb hl ht
  let A : C.Model δ₀ V₀ := {
    I := B.A.I
    rep := B.A.rep
    cosets := B.A.cosets
    n := B.A.n
    τ := B.A.τ
    basis := B.A.basis
    level := B.A.level
    action := by
      intro a i j u v
      have ha : FDRep.ρ V₀ a = δ₀ a • FDRep.ρ U₀ a := by
        change δ₀ a • (Representation.dual (FDRep.ρ ρ₀)) (red₀ a) =
          δ₀ a • ((1 : GM F M₀ →* ℂ) a • (Representation.dual (FDRep.ρ ρ₀)) (red₀ a))
        rw [MonoidHom.one_apply,one_smul]
      change LinearMap.toMatrix B.A.basis B.A.basis (FDRep.ρ V₀ a) (i,u) (j,v) = _
      rw [ha,map_smul,Matrix.smul_apply,smul_eq_mul,B.A.action,MonoidHom.one_apply]
      split <;> simp }
  refine ⟨⟨A,B.center,?_⟩⟩
  intro hr
  obtain ⟨D⟩ := B.positive hr
  exact ⟨⟨D.ζ,D.β,D.add,D.character,D.mul,D.torus,D.linear⟩⟩

set_option maxHeartbeats 1400000 in
/-- The complete scalar chart, including integral skew coordinates,
the determinant twist, the torus norm and the linear trace phase. -/
theorem scalar (hm : r₀ < M₀) (hν : d₀ = M₀)
    (g : L ≃ₐ[F] L) (hg : g ≠ 1) (hM : 1 < M₀)
    (η : R L M₀ →* ℂ)
    (hη : ∀ u : unitFiltration F 0, η (DVR.unitMap F L M₀ u) = (ν u.val:ℂ)⁻¹) :
    (∀ (a : GM F M₀) (x : Matrix3 (ResidueField F)) (v : (ringOfIntegers F)ˣ),
      DVR.red F M₀ v = (Top.matrixShift F M₀ hM π hπ x).val.det →
      f₀ (a * Top.matrixShift F M₀ hM π hπ x) =
        (ν ((unitGroupMulEquivRingOfIntegers F).symm v).val:ℂ)⁻¹ * f₀ a) ∧
    ∀ c : (ResidueField F)ˣ,
      Nonempty (InducingTable (residueCard F) r₀ M₀ (P₀ 0) f₀ p₀ t₀
        (Finset.univ.filter fun x =>
          Top.matrixRes F M₀ hM x = (c:ResidueField F) • (1 : Matrix3 (ResidueField F)))
        (Finset.univ.filter fun t => Top.residue L M₀ hM (Top.coordinate L χ₀ t) =
          algebraMap (ResidueField F) (ResidueField L) (c:ResidueField F))
        (DVR.window F L M₀ g hdeg hres he hg hM η)) := by
  have hr := regular_conductor_pos F L hdeg (data F L θ) θ.property
  let C : Skew.Chart F L r₀ M₀ := ⟨g,hdeg,hres,he,hg,hr,hm⟩
  have hb : C.D.V.val 0 0 = 1 := by
    change DVR.red L M₀ 1 = 1
    exact map_one _
  obtain ⟨A⟩ := inducing_model F L hdeg hres θ hθ ν C hν.le
    C.D.read (C.D.read_bijective hb) C.D.read_linear C.D.read_mult
  exact ⟨C.translation π hπ ν hν.le A.A,
    C.table χ₀ π hπ ψ hψ θ.val rfl ν hν.le rfl η hη V₀ A⟩

set_option maxHeartbeats 1200000 in
/-- On scalar residues the twist alone supplies the frequency. Resolve
the base character by exact conductor, linearize the determinant and
norm, and use the same nonzero scalar in both restriction formulas. -/
theorem scalar_restriction (hm : r₀ < M₀) (hν : d₀ = M₀)
    (g : L ≃ₐ[F] L) (hg : g ≠ 1) (hM : 1 < M₀)
    (η : R L M₀ →* ℂ)
    (hη : ∀ u : unitFiltration F 0, η (DVR.unitMap F L M₀ u) = (ν u.val:ℂ)⁻¹) :
    Nonempty (InflatedRestriction (ResidueField F) (ResidueField L)
      (Top.matrixLayer F M₀ hM π hπ ψ hψ)
      (torus_layer F L θ ν he π hπ ψ hψ hM) f₀ t₀ r₀
      (DVR.window F L M₀ g hdeg hres he hg hM η)) := by
  obtain ⟨c,hc⟩ := Top.label F M₀ hM π hπ ψ hψ ν hν
  obtain ⟨hmat,htab⟩ := scalar F L hdeg hres θ hθ ν he π hπ ψ hψ hm hν g hg hM η hη
  obtain ⟨D⟩ := htab c
  refine ⟨⟨c, Top.inflated_matrix F M₀ hM π hπ ψ hψ ν c hc _ hmat, ?_, ?_⟩⟩
  · intro t u
    have hp : ord L (baseUnit F L π:L) = 1 := by
      change ord L (algebraMap F L (π:F)) = 1
      rw [ord_algebraMap,he,one_nsmul,hπ]
    let v := (unitGroupMulEquivRingOfIntegers L).symm (Top.unitLift L M₀ hM (baseUnit F L π) hp u)
    have hχ : (χ₀).character v.val = Top.character L M₀ hM (baseUnit F L π) hp
        (traceAddCharData F L ψ)
        (algebraMap (ResidueField F) (ResidueField L) (c:ResidueField F) * u) := by
      change (data F L θ).character v.val * ν.compNorm v.val = _
      rw [Top.low_trivial L M₀ hM _ hp (data F L θ) hm u, one_mul]
      exact Top.unitLift_value F M₀ hM π hπ ψ hψ L hp
        ((trace_conductor F L he ψ).trans hψ) ν c hc u
    suffices t₀ (t * unitFiltrationQuotientMk L (Nat.zero_le M₀) v) =
        ((χ₀).character v.val:ℂ)⁻¹ * t₀ t by
      rw [hχ] at this
      exact this
    rw [torusCharacter,torusCharacter,map_mul,quasiCharOnUnitQuotient_mk,
      Units.val_mul,mul_inv_rev]
  · convert D using 1 <;> ext <;> simp [Top.matrixLayer,torus_layer,Top.torusLayer]

set_option maxHeartbeats 800000 in
/-- Dispatch by exact conductors, including the case of an equal-depth
twist of a minimal character. -/
theorem finite_type :
    Nonempty (FiniteType (residueCard F) r₀ M₀ P₀ f₀ p₀ t₀) := by
  have hr := regular_conductor_pos F L hdeg (data F L θ) θ.property
  have hc := conductor_max F L he θ hθ ν
  have hM : 0 < M₀ := by omega
  have hi := phase_conjugate F π ψ M₀ 0
  have hp := phase_inner F π hπ ψ hψ M₀
  by_cases hm : r₀ < M₀
  · have hν : d₀ = M₀ := by omega
    letI : Nontrivial (L ≃ₐ[F] L) := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [IsGalois.card_aut_eq_finrank,hdeg]; decide)
    obtain ⟨g,hg⟩ := exists_ne (1 : L ≃ₐ[F] L)
    obtain ⟨η,hη⟩ := DVR.extension F L M₀ he hM ν hν
    obtain ⟨D⟩ := scalar_restriction F L hdeg hres θ hθ ν he π hπ ψ hψ hm hν g hg (by omega) η hη
    let E := D.orbit _ _ (closeTrace F) (Top.close F M₀ (by omega) π hπ)
    refine E.finiteType _ _ hr hm hi hp (trace_degree F L hdeg hres θ hθ ν) ?_
    obtain ⟨u,hu⟩ := top_nontrivial F ν hM hν
    refine ⟨u,?_⟩
    change η (DVR.base F L M₀ u) ≠ 1
    rw [DVR.restrict_top F L M₀ ν η hη u]
    exact hu
  have hg : (Fintype.card (GM F M₀):ℂ) = groupOrder (residueCard F) M₀ :=
    group_card_complex F hM
  have ht : (Fintype.card (Torus L χ₀):ℂ) = torusOrder (residueCard F) M₀ := by
    rw [← Nat.card_eq_fintype_card]
    exact torus_card F L hM hres
  by_cases h : r₀ = 1
  · have hM₁ : M₀ = 1 := by omega
    obtain ⟨⟨E,R,⟨D⟩⟩,n,ρ,hρ,hn⟩ :=
      cuspidal F L hdeg hres θ hθ ν he π hπ ψ hψ h hM₁
    letI := residueFieldFintype F
    have hq : Nat.card (ResidueField F) = residueCard F := Nat.card_eq_fintype_card
    obtain ⟨A⟩ := D.cuspidal hq hi (hg.trans (by rw [hM₁])) (ht.trans (by rw [hM₁]))
    exact ⟨.tame h hM₁ A ρ hρ hn (phase_one F π hπ ψ hψ hM₁)⟩
  have heq : M₀ = r₀ := by omega
  obtain ⟨D⟩ :=
    elliptic F L hdeg hres θ hθ ν he π hπ ψ hψ (by omega) heq (by omega)
  let E := D.orbit _ _ (closeTrace F) (Top.close F M₀ (by omega) π hπ)
  exact E.finiteType _ _ (by omega) heq hi hp
    (hg.trans (by rw [heq])) (ht.trans (by rw [heq]))

set_option maxHeartbeats 600000 in
/-- Matrix Gauss sum of the twisted finite type, normalized by its degree.
The summation is over GL₃(O_F / p_F^M). -/
theorem matrix_gauss :
    (∑ g, P₀ 0 g * f₀ g) / dimension (residueCard F) r₀ =
      (residueCard F:ℂ)^(3*M₀) * finiteGaussSum χ₀ (traceAddCharData F L ψ)
        (denominator F L he π hπ χ₀ ψ hψ) := by
  obtain ⟨H⟩ := finite_type F L hdeg hres θ hθ ν he π hπ ψ hψ
  rw [H.matrix_gauss,torus_gauss]
  apply (div_eq_iff (dimension_ne_zero F r₀)).mpr
  ring

/-- Lemma 7.3 with the determinant twist, the inflated **untwisted**
type, the inversion and the dimension in the manuscript's order. -/
theorem matrix_gauss_explicit :
    (∑ g : GM F M₀, P₀ 0 g * δ₀ g * FDRep.character ρ₀ (red₀ g)⁻¹) /
      (Module.finrank ℂ ρ₀:ℂ) =
      (residueCard F:ℂ)^(3*M₀) * ∑ t, t₀ t * p₀ t := by
  have htor : (∑ t, t₀ t * p₀ t) = ∑ t, p₀ t * t₀ t :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [htor,torus_gauss,← matrix_gauss F L hdeg hres θ hθ ν he π hπ ψ hψ,
    original_degree F L hdeg hres θ hθ]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_assoc,trace,dualType,trace_inflate]

end ClassicalType
end
end GL3LLC.LocalUnram
