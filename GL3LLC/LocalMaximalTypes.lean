import GL3LLC.ManuscriptLocalProofs
import GL3LLC.LocalCompactCenter
open LanglandsFirstMainLemma
namespace GL3LLC.LocalTypes
open AutomorphicCubic GodementJacquet Section17Supercuspidal Section17ClassicalDepth
open ClassicalIntertwining ManuscriptLocalProofs VectorInduction
open scoped Classical
noncomputable section

/-!
# Simple types at arbitrary level and the converse in Proposition 5.3

Classical data use the normalizer J of a character of H. A maximal
extended type is tested by the definition in Bushnell §4.3: occurrence,
irreducibility and exact self-intertwining. We use no parametrization of
extensions in the proof for a minimal cubic field. Restriction to the
Heisenberg group and self-intertwining are checked directly.
-/

section General
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {I J : Subgroup G}
    (Λ : Representation ℂ I V) (Δ : Representation ℂ J W)

/-- Nonzero intertwiner on the intersection. -/
def Meets (g : G) : Prop :=
  ∃ f : V →ₗ[ℂ] V, (∃ v, f v ≠ 0) ∧
    ∀ (u : G) (hu : u ∈ I) (hv : g*u*g⁻¹ ∈ I) (v : V),
      f (Λ ⟨u,hu⟩ v) = Λ ⟨g*u*g⁻¹,hv⟩ (f v)

def Conjugate : Prop :=
  ∃ (g : G) (e : V ≃ₗ[ℂ] W), (∀ u, u ∈ I ↔ g*u*g⁻¹ ∈ J) ∧
    ∀ (u : G) (hu : u ∈ I) (hv : g*u*g⁻¹ ∈ J) (v : V),
      e (Λ ⟨u,hu⟩ v) = Δ ⟨g*u*g⁻¹,hv⟩ (e v)

theorem inside (v : V) (hv : v ≠ 0) (g : G) (hg : g ∈ I) : Meets Λ g := by
  let t : I := ⟨g,hg⟩
  refine ⟨Λ t,⟨v,fun he => hv ?_⟩,?_⟩
  · have h := congrArg (Λ t⁻¹) he
    rwa [map_zero,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one] at h
  intro u hu hgu w
  let s : I := ⟨u,hu⟩
  change Λ t (Λ s w) = Λ (t*s*t⁻¹) (Λ t w)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right]

theorem restrict_meets {H : Subgroup G} (h : H ≤ I) (θ : H →* ℂˣ)
    (hθ : ∀ (x : H) v, Λ (Subgroup.inclusion h x) v = (θ x:ℂ) • v)
    {g : G} (hi : Meets Λ g) : Intertwines H θ g := by
  obtain ⟨f,⟨v,hv⟩,e⟩ := hi
  intro k hk hc
  have eq := e k (h hk) (h hc) v
  rw [show Λ ⟨k,h hk⟩ v = _ from hθ ⟨k,hk⟩ v,
      show Λ ⟨g*k*g⁻¹,h hc⟩ (f v) = _ from hθ ⟨_,hc⟩ _, map_smul] at eq
  exact Units.ext ((smul_left_injective ℂ hv) eq.symm)

theorem irreducible_of_restriction {P : Subgroup G} (h : P ≤ I)
    (hi : Representation.IsIrreducible (Λ.comp (Subgroup.inclusion h))) :
    Λ.IsIrreducible := by
  let ρ := Λ.comp (Subgroup.inclusion h)
  let f : Subrepresentation Λ → Subrepresentation ρ :=
    fun U => ⟨U.toSubmodule,fun x _ hu => U.apply_mem_toSubmodule _ hu⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subrepresentation.ext (congrArg (fun X : Subrepresentation ρ => X.toSubmodule) e)
  letI : Nontrivial (Subrepresentation Λ) := ⟨⊥,⊤,fun h =>
    (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) (congrArg f h)⟩
  exact ⟨fun U => (IsSimpleOrder.eq_bot_or_eq_top (f U)).imp
    (fun e => inj (show f U = f ⊥ from e)) (fun e => inj (show f U = f ⊤ from e))⟩

theorem scalar_induction (ρ : Representation ℂ G W) (hi : IsInduced I Λ ρ)
    (z : I) (hz : ∀ x : G, x*z.val = z.val*x) (c : ℂ) :
    (∀ w, ρ z.val w = c • w) ↔ ∀ v, Λ z v = c • v := by
  obtain ⟨e,he⟩ := hi
  constructor
  · intro h v
    have a := he z.val (e.symm (includeOne I Λ v))
    rw [h,map_smul,e.apply_symm_apply] at a
    have b := congrArg (fun f => f.val 1) a.symm
    rw [rep_apply,one_mul,includeOne_apply] at b
    simpa using b
  · intro h v
    apply e.injective
    rw [he,map_smul]
    apply Subtype.ext
    funext x
    rw [rep_apply,hz,(e v).property.1,h]
    rfl

end General

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Coordinates of a positive simple stratum. The membership predicate
below fixes the classical recursive H¹ and the simple characters. -/
structure Stratum (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  E : Type
  [fieldE : Field E]
  [valE : ValuativeRel E]
  [topE : TopologicalSpace E]
  [localE : IsNonarchimedeanLocalField E]
  [alg : Algebra F E]
  [extVal : ValuativeExtension F E]
  [fin : Module.Finite F E]
  ι : E →ₐ[F] Mat F
  β : E
  n : ℕ
  positive : 0 < n
  units : Subgroup (Group3 F)
  first : Subgroup (Group3 F)
  H : Subgroup (Group3 F)
  θ : H →* ℂˣ
  /-- E-purity preserves the first principal subgroup of the order. -/
  pure : ∀ z ∈ (Units.map ι.toMonoidHom).range, ∀ v ∈ first, z⁻¹ * v * z ∈ first
  normalizer : Subgroup (Group3 F)
  normalizes : ∀ g, g ∈ normalizer ↔
    (∀ u, u ∈ H ↔ g*u*g⁻¹ ∈ H) ∧ Intertwines H θ g

namespace Stratum
attribute [instance] fieldE valE topE localE alg extVal fin

variable (D : Stratum F)
abbrev J := D.normalizer
abbrev P := D.J ⊓ D.first
abbrev J₀ := D.J ⊓ D.units
abbrev Z := (Units.map D.ι.toMonoidHom).range
abbrev degree := 3 / Module.finrank F D.E
abbrev ResGroup := Matrix.GeneralLinearGroup (Fin D.degree) (ResidueField D.E)

abbrev B := Subgroup.centralizer (D.Z : Set (Group3 F))
abbrev U := D.B ⊓ D.units
abbrev U₁ := D.U ⊓ D.first

/-- Membership in BK93 §§1.4, 3.2, Chapter 3 (Bus14 §6).
D.ι identifies E with F[β]. The order is E-pure with maximal
centralizer order. Its units and first principal subgroup are D.units
and D.first. The stratum has level D.n and k₀ < 0. H¹ and θ are
from the recursive simple-character construction for ψ. No type,
intertwining or classification assertion is included. -/
axiom simple (D : Stratum F) (ψ : LocalAddCharData F) : Prop

def doubleCoset (g : Group3 F) : Prop :=
  ∃ (u : D.P) (b : D.B) (v : D.P), g = u.val*b.val*v.val

/-- Reduction in a residue basis of the centralizer order (Bus14 §9.1). -/
axiom residueMap (D : Stratum F) (r : D.J₀ →* D.ResGroup) : Prop

/-- Bus14 §§6.5, 9.1. The two quotient maps use the same basis. -/
axiom groups (D : Stratum F) (ψ : LocalAddCharData F) (hc : ψ.conductor = -1)
    (hs : D.simple ψ) :
    D.H ≤ D.P ∧ D.P ≤ D.J₀ ∧ D.U ≤ D.J₀ ∧
    (∀ g, g ∈ D.J ↔ ∃ (z : D.Z) (u : D.U) (v : D.P), g = z.val*u.val*v.val) ∧
    (∀ g, Intertwines D.H D.θ g ↔ D.doubleCoset g) ∧
    ∃ r : D.J₀ →* D.ResGroup, D.residueMap r ∧ (∀ x : D.J₀, r x = 1 ↔ x.val ∈ D.P) ∧
      ∀ y : D.ResGroup, ∃ x : D.J₀, x.val ∈ D.U ∧ r x = y

def Reduction (r : D.J₀ →* D.ResGroup) : Prop :=
  (∀ x : D.J₀, r x = 1 ↔ x.val ∈ D.P) ∧
  ∀ y : D.ResGroup, ∃ x : D.J₀, x.val ∈ D.U ∧ r x = y

theorem reductions (h : D.U ≤ D.J₀) (r : D.J₀ →* D.ResGroup) (hr : D.Reduction r) :
    let s := r.comp (Subgroup.inclusion h)
    (∀ x : D.U, s x = 1 ↔ x.val ∈ D.U₁) ∧
    Nonempty (D.J₀ ⧸ r.ker ≃* D.U ⧸ s.ker) ∧ Nonempty (D.U ⧸ s.ker ≃* D.ResGroup) := by
  intro s
  have h₁ : Function.Surjective r := by
    intro y
    obtain ⟨x,_,hx⟩ := hr.2 y
    exact ⟨x,hx⟩
  have h₂ : Function.Surjective s := by
    intro y
    obtain ⟨x,hx,hy⟩ := hr.2 y
    exact ⟨⟨x.val,hx⟩,hy⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective s h₂
  refine ⟨fun x => ?_,⟨(QuotientGroup.quotientKerEquivOfSurjective r h₁).trans e.symm⟩,⟨e⟩⟩
  change r (Subgroup.inclusion h x) = 1 ↔ _
  rw [hr.1]
  exact ⟨fun hx => ⟨x.property,hx.2⟩,fun hx => ⟨(h x.property).1,hx.2⟩⟩

def Wild (κ : FDRep ℂ D.J) : Prop :=
  Representation.IsIrreducible (κ.ρ.comp (Subgroup.inclusion (show D.P ≤ D.J from inf_le_left))) ∧
  (∃ h : D.H ≤ D.J, ∀ (x : D.H) v, κ.ρ (Subgroup.inclusion h x) v = (D.θ x:ℂ) • v) ∧
  ∀ g, Meets κ.ρ g ↔ Intertwines D.H D.θ g

/-- BK93 (5.1.1), §5.2 and Bus14 §9.2, extension to the full
normalizer. The restriction of κ supplies the existence of η. -/
axiom extensions (D : Stratum F) (ψ : LocalAddCharData F) (hc : ψ.conductor = -1)
    (hs : D.simple ψ) (h : D.H ≤ D.P) :
    Heisenberg D.H D.P h D.θ ∧ ∃ κ, D.Wild κ

end Stratum

open LocalUnram

/-- Positive strata and the depth-zero case. We can choose the standard
maximal order at depth zero, since the equivalence relation is conjugacy. -/
def Maximal (ψ : LocalAddCharData F) (H : Subgroup (Group3 F)) (θ : H →* ℂˣ)
    (J : Subgroup (Group3 F)) (n e : ℕ) : Prop :=
  (H = Compact.kernel F 1 ∧ θ = 1 ∧ J = Compact.centerK F ∧ n = 0 ∧ e = 1) ∨
  ∃ D : Stratum F, D.simple ψ ∧ D.H = H ∧ D.J = J ∧ D.n = n ∧ ramificationIndex F D.E = e ∧
    ∀ (u : Group3 F) (hu : u ∈ D.H) (hv : u ∈ H), D.θ ⟨u,hu⟩ = θ ⟨u,hv⟩

variable {I J : Subgroup (Group3 F)} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

def TypeAt (ψ : LocalAddCharData F) (n e : ℕ) (Λ : Representation ℂ J W) : Prop :=
  Λ.IsIrreducible ∧ (∀ g, Meets Λ g ↔ g ∈ J) ∧
    ∃ (H : Subgroup (Group3 F)) (θ : H →* ℂˣ) (h : H ≤ J),
      Maximal ψ H θ J n e ∧ ∃ w : W, w ≠ 0 ∧
        ∀ x : H, Λ (Subgroup.inclusion h x) w = (θ x:ℂ) • w

namespace ClassicalInput

/-- Bus14 §4.3 Classification Theorem, BK93 Ch. 6 and (8.4.1).
TypeAt is the definition on p.11, not a condition on an induction. -/
axiom induce (ψ : LocalAddCharData F) (hc : ψ.conductor = -1) {n e : ℕ}
    (Λ : Representation ℂ J W) (ht : TypeAt ψ n e Λ)
    (ρ : Representation ℂ (Group3 F) V) (hi : IsInduced J Λ ρ) : IsSupercuspidal ρ

axiom exhaust (ψ : LocalAddCharData F) (hc : ψ.conductor = -1)
    (ρ : Representation ℂ (Group3 F) V) (hr : IsSupercuspidal ρ) :
    ∃ (n e : ℕ) (J : Subgroup (Group3 F)) (Λ : FDRep ℂ J),
      TypeAt ψ n e Λ.ρ ∧ IsInduced J Λ.ρ ρ

axiom conjugacy (ψ : LocalAddCharData F) (hc : ψ.conductor = -1)
    {n e n' e' : ℕ} (Λ : Representation ℂ I V) (Δ : Representation ℂ J W)
    (ht : TypeAt ψ n e Λ) (ht' : TypeAt ψ n' e' Δ) :
    Nonempty (Representation.Equiv (rep I Λ) (rep J Δ)) ↔ Conjugate Λ Δ

/-- The local simple stratum conductor formula, BH14 §2.1. -/
axiom conductor (ψ : LocalAddCharData F) (hc : ψ.conductor = -1) {n e : ℕ}
    (Λ : Representation ℂ J W) (ht : TypeAt ψ n e Λ)
    (ρ : Representation ℂ (Group3 F) V) (hr : IsSupercuspidal ρ) (hi : IsInduced J Λ ρ) :
    swanConductor F ρ * e = 3*n

end ClassicalInput

variable (ψ : LocalAddCharData F) (hc : ψ.conductor = -1)

theorem stratum_groups (D : Stratum F) (hc : ψ.conductor = -1) (hs : D.simple ψ) :
    (∀ g, g ∈ D.J ↔ ∃ (z : D.Z) (u : D.U) (v : D.P), g = z.val*u.val*v.val) ∧
    (∃ (r : D.J₀ →* D.ResGroup) (s : D.U →* D.ResGroup),
      (∀ x, r x = 1 ↔ x.val ∈ D.P) ∧ (∀ x, s x = 1 ↔ x.val ∈ D.U₁) ∧
      Nonempty (D.J₀ ⧸ r.ker ≃* D.U ⧸ s.ker) ∧ Nonempty (D.U ⧸ s.ker ≃* D.ResGroup)) ∧
    ∃ h : D.H ≤ D.P, Heisenberg D.H D.P h D.θ ∧
      ∃ κ : FDRep ℂ D.J, D.Wild κ ∧ ∀ g, Meets κ.ρ g ↔ D.doubleCoset g := by
  obtain ⟨h,_,hu,hJ,hI,r,_,hr⟩ := D.groups ψ hc hs
  obtain ⟨hη,κ,hκ⟩ := D.extensions ψ hc hs h
  exact ⟨hJ,⟨r,r.comp (Subgroup.inclusion hu),hr.1,D.reductions hu r hr⟩,h,hη,κ,hκ,fun g =>
    (hκ.2.2 g).trans (hI g)⟩

/-- Cuspidality over a finite field, by the standard maximal parabolics.
Use also the canonically isomorphic level-one quotient ring. -/
def Cuspidal {d : ℕ} {k : Type} [CommRing k]
    (σ : FDRep ℂ (Matrix.GeneralLinearGroup (Fin d) k)) : Prop :=
  Representation.IsIrreducible σ.ρ ∧ ∀ r : ℕ, 0 < r → r < d →
    ∀ v : σ, (∀ u : Matrix.GeneralLinearGroup (Fin d) k, (∀ i j : Fin d, r ≤ i.val ∨ j.val < r →
      u.val i j = (1 : Matrix (Fin d) (Fin d) k) i j) → σ.ρ u v = v) → v = 0


structure Positive (ψ : LocalAddCharData F) where
  D : Stratum F
  hs : D.simple ψ
  κ : FDRep ℂ D.J
  hκ : D.Wild κ
  r : D.J₀ →* D.ResGroup
  hr : D.residueMap r
  reduction : D.Reduction r
  σ : FDRep ℂ D.ResGroup
  cuspidal : Cuspidal σ
  δ : Representation ℂ D.J σ
  extendsOn : ∀ x : D.J₀, δ (Subgroup.inclusion (show D.J₀ ≤ D.J from inf_le_left) x) = σ.ρ (r x)

abbrev Positive.typeRep (P : Positive ψ) := Representation.tprod P.κ.ρ P.δ

structure LevelZero (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  σ : FDRep ℂ (GM F 1)
  cuspidal : Cuspidal σ
  δ : Representation ℂ (Compact.centerK F) σ
  extendsOn : ∀ k, δ (Compact.incl F k) = σ.ρ (LocalUnram.reduce F 1 k)

namespace ClassicalInput

/-- Bus14 §9.3, Proposition, in both directions, and §4.3 at level zero.
The scalar on a prime element is unrestricted. -/
axiom tensor (hc : ψ.conductor = -1) (P : Positive ψ) :
    TypeAt ψ P.D.n (ramificationIndex F P.D.E) (P.typeRep ψ)

axiom depthZero (hc : ψ.conductor = -1) (P : LevelZero F) :
    TypeAt ψ 0 1 P.δ

axiom decomposition (hc : ψ.conductor = -1) {n e : ℕ} (Λ : Representation ℂ J W)
    (ht : TypeAt ψ n e Λ) :
    (∃ P : Positive ψ, Conjugate Λ (P.typeRep ψ)) ∨
    (∃ P : LevelZero F, Conjugate Λ P.δ)

/-- Minimal-element group and simple character descriptions, Bus14 §§3–4.
No conclusion about induction or the extension is part of this input. -/
axiom minimal_groups {m : ℕ} (A : CubicParameter F m) (hm : 0 < m) (hc : ψ.conductor = -1)
    (hmin : A.Minimal) (hs : A.IsSimple ψ) :
    Maximal ψ A.H A.θ (extended A hm) m 3

end ClassicalInput

include hc in
theorem classification {n e : ℕ} (Λ : Representation ℂ J W) (ht : TypeAt ψ n e Λ)
    (ρ : Representation ℂ (Group3 F) V) (hi : IsInduced J Λ ρ) :
    IsSupercuspidal ρ ∧ swanConductor F ρ * e = 3*n ∧
    ∀ (u : Fˣ) (hu : scalar F u ∈ J) (c : ℂ),
      (∀ w, ρ (scalar F u) w = c • w) ↔ ∀ v, Λ ⟨scalar F u,hu⟩ v = c • v := by
  have hr := ClassicalInput.induce ψ hc Λ ht ρ hi
  exact ⟨hr, ClassicalInput.conductor ψ hc Λ ht ρ hr hi,
    fun u hu c => scalar_induction Λ ρ hi ⟨_,hu⟩ (fun x => (GJ.scalar_commute F u x).symm) c⟩

include hc in
theorem classification_iff (ρ : Representation ℂ (Group3 F) V) :
    IsSupercuspidal ρ ↔
    (∃ P : Positive ψ, IsInduced P.D.J (P.typeRep ψ) ρ) ∨
    (∃ P : LevelZero F, IsInduced (Compact.centerK F) P.δ ρ) := by
  constructor
  · intro h
    obtain ⟨n,e,L,Λ,ht,hi⟩ := ClassicalInput.exhaust ψ hc ρ h
    obtain ⟨i⟩ := (isInduced_iff_equiv ρ).mp hi
    rcases ClassicalInput.decomposition ψ hc Λ.ρ ht with ⟨P,hP⟩|⟨P,hP⟩
    · obtain ⟨j⟩ := (ClassicalInput.conjugacy ψ hc _ _ ht (ClassicalInput.tensor ψ hc P)).mpr hP
      exact .inl ⟨P,(isInduced_iff_equiv ρ).mpr ⟨i.trans j⟩⟩
    · obtain ⟨j⟩ := (ClassicalInput.conjugacy ψ hc _ _ ht (ClassicalInput.depthZero ψ hc P)).mpr hP
      exact .inr ⟨P,(isInduced_iff_equiv ρ).mpr ⟨i.trans j⟩⟩
  · rintro (⟨P,hi⟩|⟨P,hi⟩)
    · exact (classification ψ hc _ (ClassicalInput.tensor ψ hc P) ρ hi).1
    · exact (classification ψ hc _ (ClassicalInput.depthZero ψ hc P) ρ hi).1

section Cubic
variable {m : ℕ} (A : CubicParameter F m) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (hs : A.IsSimple ψ) (Λ : Representation ℂ (extended A hm) W)

/-- Being an extension only concerns the restriction to the principal
group. The scalar equation is the isotypic restriction to H¹. -/
def Extends : Prop :=
  Representation.IsIrreducible (Λ.comp (Subgroup.inclusion (principal_le_extended A hm))) ∧
  ∀ (g : A.H) w, Λ (Subgroup.inclusion ((simple_le_principal A hm).trans
    (principal_le_extended A hm)) g) w = (A.θ g : ℂ) • w

theorem nonzero_vector (h : Extends A hm Λ) : ∃ w : W, w ≠ 0 := by
  have hi := irreducible_of_restriction Λ _ h.1
  by_contra! hh
  apply (bot_ne_top : (⊥ : Subrepresentation Λ) ≠ ⊤)
  apply Subrepresentation.ext
  ext w
  rw [hh w]
  simp

include hc hp hs in
theorem extension_type (h : Extends A hm Λ) : TypeAt ψ m 3 Λ := by
  obtain ⟨w,hw⟩ := nonzero_vector A hm Λ h
  refine ⟨irreducible_of_restriction Λ _ h.1,fun g => ⟨fun hg => ?_,inside Λ w hw g⟩,
    A.H,A.θ,(simple_le_principal A hm).trans (principal_le_extended A hm),
    ClassicalInput.minimal_groups ψ A hm hc (A.minimal hp) hs,w,hw,fun x => h.2 x w⟩
  exact simple_intertwining F A.E A.degree A.res A.pi A.uniformizer m hm hp ψ hc
    A.β A.order A.θ hs g (restrict_meets Λ _ A.θ h.2 hg)

include hc hp hs in
theorem every_extension (h : Extends A hm Λ) (ρ : Representation ℂ (Group3 F) V)
    (hi : IsInduced _ Λ ρ) :
    IsSupercuspidal ρ ∧ swanConductor F ρ = m ∧
    (Module.finrank ℂ W)^2 = A.H.relIndex (principal A hm) ∧
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ IwahoriUnits.U F ((m : ℤ)+1) (by omega), ρ g v = v := by
  obtain ⟨w,hw⟩ := nonzero_vector A hm Λ h
  obtain ⟨hr,hcnd,_⟩ := classification ψ hc Λ (extension_type ψ hc A hm hp hs Λ h) ρ hi
  exact ⟨hr,by omega,(BK_heisenberg A hm ψ (A.minimal hp) hs hc _ h.1
    ⟨w,hw,fun k => h.2 ⟨k.val.val,k.property⟩ w⟩).1,
    fixed_from_extension A hm ψ hc ρ hs Λ h.2 hi w hw⟩

include hc hp hs in
theorem extension_conjugacy (h : Extends A hm Λ) (B : CubicParameter F m)
    (hs' : B.IsSimple ψ) (Δ : Representation ℂ (extended B hm) V) (h' : Extends B hm Δ) :
    Nonempty (Representation.Equiv (rep _ Λ) (rep _ Δ)) ↔ Conjugate Λ Δ :=
  ClassicalInput.conjugacy ψ hc _ _ (extension_type ψ hc A hm hp hs Λ h)
    (extension_type ψ hc B hm hp hs' Δ h')

include hc hm hp in
theorem minimal_iff (ρ : Representation ℂ (Group3 F) V) :
    IsSupercuspidal ρ ∧ swanConductor F ρ = m ↔
    ∃ (B : CubicParameter F m) (_ : B.IsSimple ψ)
      (T : Type) (_ : AddCommGroup T) (_ : Module ℂ T)
      (Δ : Representation ℂ (extended B hm) T), Extends B hm Δ ∧ IsInduced _ Δ ρ := by
  constructor
  · rintro ⟨hr,hsw⟩
    obtain ⟨⟨B,_,hs',_,Δ,ha,_,hirr,_,hi⟩,_⟩ := minimal_cubic_types hm ψ hc ρ hr hsw hp
    refine ⟨B,hs',_,_,_,Δ,⟨hirr,?_⟩,hi⟩
    intro x w
    apply Subtype.ext
    exact (ha _ w).trans (w.property x)
  · rintro ⟨B,hs',T,_,_,Δ,h,hi⟩
    obtain ⟨hr,hsw,_⟩ := every_extension ψ hc B hm hp hs' Δ h ρ hi
    exact ⟨hr,hsw⟩

end Cubic
end
end GL3LLC.LocalTypes
