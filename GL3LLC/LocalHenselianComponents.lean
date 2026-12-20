import GL3LLC.ManuscriptFourierAudit

/-!
# The component maps on a proper fibre and descent on a henselian disk

The models in §12.1 are over the trait Spec k[[t]]. No particular modification,
pole divisor or rank is needed. We work with geometric cohomology after the
coefficient comparison used by Component.Classical.affineLine. For a proper
fibre Y we compute H¹_c and H¹ on an open Z by applying H¹(Y, –) to j! and Rj_*.
The comparison of these two functors is defined by the unit of open restriction.

The coordinates for §12.3 are independent of the equation of a cover. In
particular the sheaves in the domain of the henselian isomorphism still carry
the constant, tame and normalization lines.
-/

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields
namespace GL3LLC.Fourier.Component.Henselian
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable (k : Type) [Field k]

abbrev trait := Spec (CommRingCat.of (PowerSeries k))
abbrev point := Spec (CommRingCat.of k)
abbrev line := Spec (CommRingCat.of k[X])

def closedPoint : point k ⟶ trait k :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

def projection : line k ⟶ point k := Spec.map (CommRingCat.ofHom Polynomial.C)

/-- Only the part of the modified model used by the argument. Y is a
proper closed subscheme lying over the closed point. -/
structure Model where
  X : Scheme.{0}
  f : X ⟶ trait k
  finiteType : LocallyOfFiniteType f
  Y : Scheme.{0}
  y : Y ⟶ point k
  proper : IsProper y
  inclusion : Y ⟶ X
  closed : IsClosedImmersion inclusion
  special : inclusion ≫ f = y ≫ closedPoint k

variable {k} (M : Model k)

/-- An affine open component together with a smooth neighbourhood. -/
structure Chart where
  j : line k ⟶ M.Y
  immersion : IsOpenImmersion j
  relative : j ≫ M.y = projection k
  U : Scheme.{0}
  n : U ⟶ M.X
  isOpen : IsOpenImmersion n
  smooth : Smooth (n ≫ M.f)
  lift : line k ⟶ U
  near : lift ≫ n = j ≫ M.inclusion

/-- The two adjunctions for an open immersion. -/
structure OpenFunctors (Z Y : Cat.{0,1}) where
  shriek : Z ⥤ Y
  pull : Y ⥤ Z
  star : Z ⥤ Y
  left : shriek ⊣ pull
  right : pull ⊣ star
  full : shriek.Full
  faithful : shriek.Faithful

/-- The geometric categories and operations, common to all charts of one
model. Generic denotes complexes on X over the geometric generic point.
Lisse denotes lisse sheaves on the entire smooth neighbourhood. -/
structure Operations where
  Generic : Cat.{0,1}
  Fibre : Cat.{0,1}
  Z : Cat.{0,1}
  zero : HasZeroMorphisms Fibre
  H : Fibre ⥤ ModuleCat.{0} ℂ
  preserves : letI := zero
              H.PreservesZeroMorphisms
  nearby : Generic ⥤ Fibre
  op : Chart M → OpenFunctors Z Fibre
  LocalGeneric : Chart M → Cat.{0,1}
  Lisse : Chart M → Cat.{0,1}
  restrict : ∀ c, Generic ⥤ LocalGeneric c
  generic : ∀ c, Lisse c ⥤ LocalGeneric c
  special : ∀ c, Lisse c ⥤ Z
  localCycles : ∀ c, LocalGeneric c ⥤ Z
  AS : k[X] → Z

variable [Finite k] [CharP k 3]

/-- Classical input. Geometric constructible complexes, nearby cycles
restricted to Y, the two open adjunctions with fully faithful extension
by zero and degree-one hypercohomology. Use the six operations of SGA 4,
Exp. XVII, and nearby cycles as in SGA 7 II, Exp. XIII. The additive
character for AS is the fixed one of Component.Classical.affineLine. -/
axiom etale [Finite k] [CharP k 3] : Operations M

variable {M}

/-- Étale locality of nearby cycles, then smooth base change for lisse
coefficients, SGA 7 II, Exp. XIII. Both apply prior to taking cohomology. -/
axiom baseChange (c : Chart M) :
  (((etale M).nearby ⋙ ((etale M).op c).pull) ≅ ((etale M).restrict c ⋙ (etale M).localCycles c)) ×
    (((etale M).generic c ⋙ (etale M).localCycles c) ≅ (etale M).special c)

/-- Disjoint base change of extension by zero, in the same geometric
categories. The hypothesis concerns the two actual open subsets of Y. -/
axiom empty (c d : Chart M) (h : Disjoint (Set.range c.j) (Set.range d.j)) (L : (etale M).Z) :
  IsZero (((etale M).op c).pull.obj (((etale M).op d).shriek.obj L))

/-- The extension hypothesis on M of §12.1. The isomorphisms are on
the generic neighbourhood and on the reduction, respectively. -/
structure Extension (c : Chart M) (A : (etale M).Generic) (L : (etale M).Z) where
  sheaf : (etale M).Lisse c
  iso : ((etale M).restrict c).obj A ≅ ((etale M).generic c).obj sheaf
  reduction : ((etale M).special c).obj sheaf ≅ L

variable (c : Chart M) (L : (etale M).Z)

abbrev compact := (etale M).H.obj (((etale M).op c).shriek.obj L)
abbrev ordinary := (etale M).H.obj (((etale M).op c).star.obj L)
abbrev middle (A : (etale M).Generic) := (etale M).H.obj ((etale M).nearby.obj A)

def unitIso : L ≅ ((etale M).op c).pull.obj (((etale M).op c).shriek.obj L) := by
  letI := ((etale M).op c).full
  letI := ((etale M).op c).faithful
  letI := ((etale M).op c).left.unit_isIso_of_L_fully_faithful
  exact (asIso ((etale M).op c).left.unit).app L

/-- The map forgetting supports on the proper compactification. -/
def can : compact c L →ₗ[ℂ] ordinary c L :=
  ((etale M).H.map (((etale M).op c).right.homEquiv _ L (unitIso c L).inv)).hom

variable {c L} {A : (etale M).Generic} (s : Extension c A L)

def reductionIso : ((etale M).op c).pull.obj ((etale M).nearby.obj A) ≅ L :=
  (baseChange c).1.app A ≪≫ ((etale M).localCycles c).mapIso s.iso ≪≫
    (baseChange c).2.app s.sheaf ≪≫ s.reduction

def includeMap : compact c L →ₗ[ℂ] middle A :=
  ((etale M).H.map ((((etale M).op c).left.homEquiv L _).symm (reductionIso s).inv)).hom

def restrictMap : middle A →ₗ[ℂ] ordinary c L :=
  ((etale M).H.map (((etale M).op c).right.homEquiv _ L (reductionIso s).hom)).hom

/-- Lemma 12.1 for any sheaf admitting the specified lisse extension. -/
theorem maps : (restrictMap s).comp (includeMap s) = can c L :=
  open_composite (etale M).H ((etale M).op c).left ((etale M).op c).right
    (reductionIso s) (unitIso c L) rfl

theorem cross {d : Chart M} {K : (etale M).Z} (t : Extension d A K)
    (h : Disjoint (Set.range c.j) (Set.range d.j)) :
    (restrictMap s).comp (includeMap t) = 0 := by
  letI := (etale M).zero
  letI := (etale M).preserves
  exact open_disjoint (etale M).H ((etale M).op c).right (reductionIso s) ((etale M).op d).left
    (reductionIso t) (empty c d h _)

/-- The coordinate identification of the existing affine-line groups. On
a proper compactification compact cohomology is by definition cohomology
of j!, ordinary cohomology is cohomology of Rj_*, and their comparison
is induced by j! → Rj_* (SGA 4, Exp. XVII). This uses no information on
the conductor or the rank of these groups and involves no nearby cycles. -/
axiom affineCoordinates (c : Chart M) (p : k[X]) :
  let L := (etale M).AS p
  let B := Component.Classical.affineLine p
  ∃ (u : compact c L ≃ₗ[ℂ] B.compact 1) (v : ordinary c L ≃ₗ[ℂ] B.ordinary),
    v.toLinearMap.comp (can c L) = B.can.comp u.toLinearMap

theorem polynomial (c : Chart M) (p : k[X]) (hp : 0 < p.natDegree)
    (h3 : ¬ 3 ∣ p.natDegree) :
    Function.Bijective (can c ((etale M).AS p)) ∧
    Module.finrank ℂ (compact c ((etale M).AS p)) = p.natDegree - 1 := by
  obtain ⟨u,v,h⟩ := affineCoordinates c p
  refine ⟨?_, u.finrank_eq.trans (affine_dimension p hp h3)⟩
  apply (Function.Bijective.of_comp_iff' v.bijective _).mp
  change Function.Bijective (v.toLinearMap.comp (can c ((etale M).AS p)))
  rw [h]
  exact (affine_clean p hp h3).comp u.bijective

/-- All positive degrees prime to three, with the cohomology and both
maps on the given chart. -/
theorem polynomial_maps (p : k[X]) (t : Extension c A ((etale M).AS p))
    (hp : 0 < p.natDegree) (h3 : ¬ 3 ∣ p.natDegree) :
    Function.Bijective ((restrictMap t).comp (includeMap t)) ∧
    Module.finrank ℂ (compact c ((etale M).AS p)) = p.natDegree - 1 ∧
    ∃ q : middle A →ₗ[ℂ] compact c ((etale M).AS p), q.comp (includeMap t) = LinearMap.id := by
  obtain ⟨hb,hd⟩ := polynomial c p hp h3
  exact ⟨by rwa [maps], hd, splitting _ _ _ (maps t) hb⟩

/-- The two cases of Lemma 12.1. natDegree is the actual degree,
so lower terms are unrestricted and the indicated leading term is nonzero. -/
theorem quadratic_quartic (p : k[X]) (t : Extension c A ((etale M).AS p))
    (h : p.natDegree = 2 ∨ p.natDegree = 4) :
    Function.Bijective ((restrictMap t).comp (includeMap t)) ∧
    Module.finrank ℂ (compact c ((etale M).AS p)) = (if p.natDegree = 2 then 1 else 3) ∧
    ∃ q : middle A →ₗ[ℂ] compact c ((etale M).AS p), q.comp (includeMap t) = LinearMap.id := by
  have he : (if p.natDegree = 2 then 1 else 3) = p.natDegree - 1 := by
    split <;> omega
  rw [he]
  exact polynomial_maps p t (by omega) (by omega)

/-- Simultaneous splitting for a finite collection on the very same
proper fibre, with no uniform degree or choice of chart required. -/
theorem disjoint_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : ι → Chart M) (p : ι → k[X])
    (t : ∀ i, Extension (z i) A ((etale M).AS (p i)))
    (hp : ∀ i, 0 < (p i).natDegree) (h3 : ∀ i, ¬ 3 ∣ (p i).natDegree)
    (hd : ∀ i j, i ≠ j → Disjoint (Set.range (z i).j) (Set.range (z j).j)) :
    ∃ q : middle A →ₗ[ℂ] (∀ i, compact (z i) ((etale M).AS (p i))),
      q.comp (LinearMap.lsum ℂ _ ℂ (fun i => includeMap (t i))) = LinearMap.id := by
  exact split_family (fun i => includeMap (t i)) (fun i => restrictMap (t i))
    (fun i => can (z i) _) (fun i => maps (t i))
    (fun i => (polynomial _ (p i) (hp i) (h3 i)).1)
    (fun i j h => cross (t i) (t j) (hd i j h))

section Disk

open LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Geometric coordinates for the henselian disk. The condition is on
the disk, not on a chosen centre, scale, or equation for the integrands. -/
structure StableDisk where
  centre : AlgebraicClosure F
  scale : AlgebraicClosure F
  nonzero : scale ≠ 0
  stable : ∀ g : W F, g.val '' disk F centre scale = disk F centre scale

variable {F} (D : StableDisk F)

/-- Geometric sheaves on the henselian generic chart, with the pullbacks
by inverse automorphisms, so the resulting actions are left actions. -/
structure Site (G : Type) [Group G] where
  Sh : Cat.{0,1}
  pull : G → Sh ⥤ Sh
  unit : pull 1 ≅ 𝟭 Sh
  mul : ∀ g h, pull h ⋙ pull g ≅ pull (g*h)

/-- Classical input. Inverse image on the geometric étale site of the
given stable henselian disk and its composition constraints. Use the
full constructible coefficients, with the same comparison throughout. -/
axiom diskSite (D : StableDisk F) : Site (W F)

/-- Weil descent on a full integrand. The cocycle uses the pullback
composition constraint, without a strictness convention for the site. -/
structure Integrand where
  obj : (diskSite D).Sh
  descent : ∀ g, ((diskSite D).pull g).obj obj ≅ obj
  one : descent 1 = (diskSite D).unit.app obj
  cocycle : ∀ g h, ((diskSite D).mul g h).app obj ≪≫ descent (g*h) =
    ((diskSite D).pull g).mapIso (descent h) ≪≫ descent g

variable {D}

/-- g acts on the actual sheaf morphism by pullback and the two
descent isomorphisms, before taking nearby cycles or cohomology. -/
def translate {I J : Integrand D} (g : W F) (f : I.obj ⟶ J.obj) : I.obj ⟶ J.obj :=
  (I.descent g).inv ≫ ((diskSite D).pull g).map f ≫ (J.descent g).hom

@[ext] structure WeilHom (I J : Integrand D) where
  arrow : I.obj ⟶ J.obj
  comm : ∀ g, ((diskSite D).pull g).map arrow ≫ (J.descent g).hom =
    (I.descent g).hom ≫ arrow

instance : Category (Integrand D) where
  Hom := WeilHom
  id I := ⟨𝟙 I.obj, fun g => by simp⟩
  comp f h := ⟨f.arrow ≫ h.arrow, fun g => by
    rw [Functor.map_comp, Category.assoc, h.comm, ← Category.assoc, f.comm,
      Category.assoc]⟩
  id_comp f := WeilHom.ext (Category.id_comp f.arrow)
  comp_id f := WeilHom.ext (Category.comp_id f.arrow)
  assoc f g h := WeilHom.ext (Category.assoc f.arrow g.arrow h.arrow)

variable {I J : Integrand D}

/-- Obtain the map and its inverse in the Weil category from the
invariance of the forward isomorphism alone. -/
def descend (f : I.obj ≅ J.obj) (hf : ∀ g, translate (I := I) (J := J) g f.hom = f.hom) :
    I ≅ J := by
  have he (g : W F) : ((diskSite D).pull g).map f.hom ≫ (J.descent g).hom =
      (I.descent g).hom ≫ f.hom := by
    have h := congrArg (fun a => (I.descent g).hom ≫ a) (hf g)
    unfold translate at h
    simpa only [Iso.hom_inv_id_assoc] using h
  refine ⟨⟨f.hom, he⟩, ⟨f.inv, ?_⟩, WeilHom.ext f.hom_inv_id, WeilHom.ext f.inv_hom_id⟩
  intro g
  apply (cancel_mono f.hom).mp
  rw [Category.assoc, ← he, ← Category.assoc, ← Functor.map_comp,
    f.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
    f.inv_hom_id, Category.comp_id]

/-- The category Z of Weil complexes on the geometric reduction of the
disk. Nearby cycles are taken on the full integrands. Hc is compactly
supported cohomology in degree one with its induced Weil action. -/
structure DiskOperations (D : StableDisk F) where
  Z : Cat.{0,1}
  cycles : Integrand D ⥤ Z
  Hc : Z ⥤ FDRep ℂ (W F)

/-- Classical input. Functoriality of geometric nearby cycles in the
Weil category (SGA 7 II, Exp. XIII) and compactly supported cohomology
(SGA 4, Exp. XVII) on the reduction of the henselian chart. The site
uses constructible coefficients from the henselian models. There is no
ambient representation or comparison of two components in this input. -/
axiom diskOperations (D : StableDisk F) : DiskOperations D

def componentFunctor (D : StableDisk F) : Integrand D ⥤ FDRep ℂ (W F) :=
  (diskOperations D).cycles ⋙ (diskOperations D).Hc

/-- Proper-fibre coordinates of a local Fourier realization with a
specified open disk. Use Weil complexes throughout. The functor
onDisk restricts the entire generic integrand to the chart.
The two structural identifications are étale locality of nearby
cycles and the computation of compact supports on a proper fibre.
They are natural in arbitrary coefficients. The two representations
to be compared may use different ambient models. -/
structure Ambient (D : StableDisk F) where
  Global : Cat.{0,1}
  Fibre : Cat.{0,1}
  onDisk : Global ⥤ Integrand D
  nearby : Global ⥤ Fibre
  op : OpenFunctors (diskOperations D).Z Fibre
  H : Fibre ⥤ FDRep ℂ (W F)
  locality : nearby ⋙ op.pull ≅ onDisk ⋙ (diskOperations D).cycles
  supports : (diskOperations D).Hc ≅ op.shriek ⋙ H

variable {V U : FDRep ℂ (W F)}

/-- V in the nearby-cycle model of the local Fourier transform.
The last isomorphism identifies the ambient group only. It does
not involve compact supports or the component map. -/
structure Realization (D : StableDisk F) (V : FDRep ℂ (W F)) where
  model : Ambient D
  sheaf : model.Global
  ambient : model.H.obj (model.nearby.obj sheaf) ≅ V

namespace Realization

variable (P : Realization D V)

abbrev full := P.model.onDisk.obj P.sheaf
abbrev C := (componentFunctor D).obj P.full

/-- The inclusion of §12.1 in the Weil category, formed by applying
H¹ to the transpose of the inverse of the restriction isomorphism. -/
def inclusion : P.C ⟶ V :=
  (P.model.supports.app ((diskOperations D).cycles.obj P.full)).hom ≫
    P.model.H.map ((P.model.op.left.homEquiv _ _).symm
      (P.model.locality.app P.sheaf).inv) ≫ P.ambient.hom

def j : P.C →ₗ[ℂ] V := P.inclusion.hom.hom.hom

theorem intertwines (g : W F) :
    (V.ρ g).comp P.j = P.j.comp (P.C.ρ g) := by
  have h := P.inclusion.comm g
  exact congrArg (fun a => a.hom.hom) h.symm

/-- Only bijectivity of the underlying inclusion is needed. -/
def componentIso (h : Function.Bijective P.j) : P.C ≅ V :=
  Action.mkIso (LinearEquiv.ofBijective P.j h).toFGModuleCatIso
    (fun g => FGModuleCat.hom_ext (P.intertwines g).symm)

variable (Q : Realization D U) (f : P.full.obj ≅ Q.full.obj)
    (hf : ∀ g, translate (I := P.full) (J := Q.full) g f.hom = f.hom)

def induced (hf : ∀ g, translate (I := P.full) (J := Q.full) g f.hom = f.hom) :
    P.C ≅ Q.C :=
  (componentFunctor D).mapIso (descend f hf)

theorem induced_intertwines (g : W F) :
    (Q.C.ρ g).comp (FDRep.isoToLinearEquiv (P.induced Q f hf)).toLinearMap =
      (FDRep.isoToLinearEquiv (P.induced Q f hf)).toLinearMap.comp (P.C.ρ g) := by
  exact congrArg (fun a => a.hom.hom) ((P.induced Q f hf).hom.comm g).symm

/-- Lemma 12.3. The resulting Weil isomorphism is characterized by
its value on *every* component class, so its underlying linear map is
exactly j₂ ∘ H¹_c(RΨ ι_D) ∘ j₁⁻¹. -/
theorem equivariance (hP : Function.Bijective P.j) (hQ : Function.Bijective Q.j) :
    ∃ e : V ≅ U, ∀ x : P.C, FDRep.isoToLinearEquiv e (P.j x) =
      Q.j (FDRep.isoToLinearEquiv (P.induced Q f hf) x) := by
  refine ⟨(P.componentIso hP).symm ≪≫ P.induced Q f hf ≪≫ Q.componentIso hQ, ?_⟩
  intro x
  exact congrArg (fun z => Q.j (FDRep.isoToLinearEquiv (P.induced Q f hf) z))
    ((LinearEquiv.ofBijective P.j hP).symm_apply_apply x)

end Realization

end Disk

end
end GL3LLC.Fourier.Component.Henselian
