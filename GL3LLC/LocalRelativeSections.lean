import GL3LLC.LocalThree
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Sections 11.2 and 11.3 on smooth relative curves

A finite line means the isomorphism class of the finite étale torsor of
frames. For a finite coefficient ring take its group of units. Pullbacks
below are over arbitrary schemes, even disconnected or nonreduced ones.
Only the *original* formal disk and parameter line use a generic point.

The proof uses the local checked versions of affine-line detection and
the three substitutions. In the tame case we retain the Kummer extension
itself, so compatibility on the new base is an equality of torsor classes
obtained by restriction of this very extension.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace GL3LLC.Fourier.RelativeSection

open AffineEtale LocalWeil RelativeBasis
open CubicInductionConstant LaurentConstants Geometry

noncomputable section

abbrev Aff (R : Type) [CommRing R] := Spec (CommRingCat.of R)

variable {R S : Type} [CommRing R] [CommRing S]
  {X Y Z : Scheme.{0}} {B C : Type} [CommGroup B] [CommGroup C]

abbrev mapSpec (f : R →+* S) := Spec.map (CommRingCat.ofHom f)

/-- A finite étale frame torsor. The action is simply transitive on
geometric fibres. We use right actions. -/
structure Frame (X : Scheme.{0}) (B : Type) [CommGroup B] where
  space : Scheme.{0}
  p : space ⟶ X
  [fin : IsFinite p]
  [et : Etale p]
  act : B → (space ⟶ space)
  over_base : ∀ b, act b ≫ p = p
  one : act 1 = 𝟙 _
  mul : ∀ b c, act (b*c) = act b ≫ act c
  inhabited : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Aff K ⟶ X),
    ∃ u : Aff K ⟶ space, u ≫ p = x
  transitive : ∀ (K : Type) [Field K] [IsAlgClosed K] (u v : Aff K ⟶ space),
    u ≫ p = v ≫ p → ∃! b, u ≫ act b = v

attribute [instance] Frame.fin Frame.et

namespace Frame

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc

/-- Every equivariant morphism between torsors is an isomorphism. -/
def Maps (D : Frame X B) (r : B →* C) (E : Frame X C) : Prop :=
  ∃ f : D.space ⟶ E.space, f ≫ E.p = D.p ∧ ∀ b, D.act b ≫ f = f ≫ E.act (r b)

abbrev Identifies (D E : Frame X B) : Prop := D.Maps (MonoidHom.id B) E

abbrev pull (a : Y ⟶ X) (D : Frame X B) : Frame Y B where
  space := pullback a D.p
  p := pullback.fst a D.p
  act b := pullback.lift (pullback.fst a D.p) (pullback.snd a D.p ≫ D.act b)
    (by rw [Category.assoc, D.over_base, pullback.condition])
  over_base _ := pullback.lift_fst _ _ _
  one := by apply pullback.hom_ext <;> simp [D.one]
  mul b c := by apply pullback.hom_ext <;> simp [D.mul]
  inhabited K _ _ x := by
    obtain ⟨u,h⟩ := D.inhabited K (x ≫ a)
    exact ⟨pullback.lift x u h.symm,pullback.lift_fst _ _ _⟩
  transitive K _ _ u v h := by
    obtain ⟨b,hb,hu⟩ := D.transitive K (u ≫ pullback.snd a D.p) (v ≫ pullback.snd a D.p)
      (by rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, h,
        Category.assoc])
    refine ⟨b, ?_, ?_⟩
    · apply pullback.hom_ext
      · simpa using h
      · simpa [Category.assoc] using hb
    · intro c hc
      apply hu
      rw [Category.assoc, ← hc]
      simp

theorem pull_equiv (a : Y ⟶ X) (D : Frame X B) (E : Frame X C) {r : B →* C}
    (h : D.Maps r E) : (D.pull a).Maps r (E.pull a) := by
  obtain ⟨f,hf,ha⟩ := h
  refine ⟨pullback.lift (pullback.fst a D.p) (pullback.snd a D.p ≫ f)
    (by rw [Category.assoc, hf, pullback.condition]), pullback.lift_fst _ _ _, ?_⟩
  intro b
  apply pullback.hom_ext <;> simp [pull,ha]

theorem pull_twice (a : Y ⟶ X) (b : Z ⟶ Y) (D : Frame X B) :
    ((D.pull a).pull b).Identifies (D.pull (b ≫ a)) := by
  let F := D.pull a
  refine ⟨pullback.lift (pullback.fst b F.p) (pullback.snd b F.p ≫ pullback.snd a D.p)
    (by rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      pullback.condition (f := b) (g := F.p), Category.assoc]), pullback.lift_fst _ _ _, ?_⟩
  intro c
  apply pullback.hom_ext <;> simp [pull,F]

end Frame

def Line (X : Scheme.{0}) (B : Type) [CommGroup B] := Quot (@Frame.Identifies X B _)

def pull (a : Y ⟶ X) : Line X B → Line Y B :=
  Quot.lift (fun D => Quot.mk _ (Frame.pull a D)) (fun D E h => Quot.sound (Frame.pull_equiv a D E h))

theorem pull_comp (a : Y ⟶ X) (b : Z ⟶ Y) (D : Line X B) :
    pull b (pull a D) = pull (b ≫ a) D :=
  by
    induction D using Quot.ind with
    | _ F => exact Quot.sound (Frame.pull_twice a b F)

/-- Extension of the coefficient group as a relation on classes.
A morphism of frames equivariant through r exhibits E as the contracted
product of D with C. -/
def Reduces (r : B →* C) (D : Line X B) (E : Line X C) : Prop :=
  ∃ (F : Frame X B) (G : Frame X C), D = Quot.mk _ F ∧ E = Quot.mk _ G ∧ F.Maps r G

theorem Reduces.pullback {r : B →* C} {D : Line X B} {E : Line X C} (h : Reduces r D E)
    (a : Y ⟶ X) : Reduces r (pull a D) (pull a E) := by
  obtain ⟨F,G,rfl,rfl,h⟩ := h
  exact ⟨F.pull a,G.pull a,rfl,rfl,Frame.pull_equiv a F G h⟩

variable [TopologicalSpace B] [DiscreteTopology B] [Finite B]
  [TopologicalSpace C] [DiscreteTopology C] [Finite C]

namespace ClassicalInput

/-- SGA 1, Exp. V, Th. 4.1, or Stacks 0BQ8, Theorem 58.6.2.
Apply the fibre equivalence to a finite constant abelian group acting
simply transitively. Identifying a fibre with B identifies the monodromy
with translations, independently of the chosen frame. -/
axiom monodromy (R : Type) [CommRing R] [IsDomain R] (B : Type) [CommGroup B]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] :
    Line (Aff R) B ≃ Character (AffineEtale.genericPoint R) B

/-- The morphism assertion in the same theorem. -/
axiom monodromy_pull [IsDomain R] [IsDomain S] (a : R →+* S) (D : Line (Aff R) B) :
    monodromy S B (pull (mapSpec a) D) =
      (monodromy R B D).pull a (AffineEtale.genericPoint S)

/-- Full faithfulness on morphisms of frames (same source). -/
axiom monodromy_change [IsDomain R] (r : B →* C) (D : Line (Aff R) B) (E : Line (Aff R) C) :
    Reduces r D E ↔ (monodromy R C E).val = r.comp (monodromy R B D).val

end ClassicalInput

open ClassicalInput

variable {k : Type} [Field k]

/-- Shrink the curve to the neighborhood in the hypothesis, in which the
section is closed. No affineness of the neighborhood is required. -/
structure Curve (k : Type) [Field k] where
  total : Scheme.{0}
  p : total ⟶ Aff k[X]
  smooth : SmoothOfRelativeDimension 1 p
  s : Aff k[X] ⟶ total
  section_eq : s ≫ p = 𝟙 _
  closed : IsClosedImmersion s
  puncture : Scheme.{0}
  j : puncture ⟶ total
  opn : IsOpenImmersion j
  complement : Set.range j = (Set.range s)ᶜ

abbrev zeroSection (R : Type) [CommRing R] : Aff R ⟶ Aff R⟦X⟧ :=
  mapSpec PowerSeries.constantCoeff

abbrev diskOpen (R : Type) [CommRing R] : Aff (Punctured R) ⟶ Aff R⟦X⟧ :=
  mapSpec (algebraMap R⟦X⟧ (Punctured R))

/-- A formal parameter, characterized in relative dimension one by
pulling back the Cartier section to the simple zero section. -/
structure Parameter (A : Curve k) where
  disk : Aff k[X]⟦X⟧ ⟶ A.total
  base : disk ≫ A.p = mapSpec PowerSeries.C
  simple : IsPullback (zeroSection k[X]) (𝟙 _) disk A.s
  punctured : Aff (Punctured k[X]) ⟶ A.puncture
  comm : punctured ≫ A.j = diskOpen k[X] ≫ disk

/-- Classical formal coordinates along a smooth section. The conormal
of the section is an invertible module over the PID k[x], hence free.
Lift its generator through the successive infinitesimal neighborhoods
(which are affine). The associated graded is symmetric on the conormal,
so the completed ring is k[x][[v]]. See Stacks 0638, 062Z and 0AIX.
For effectivity take a quasi-compact open about the section (locally
Noetherian, hence then Noetherian) and use Bhatt, Algebraization and
Tannaka duality, Theorem 1.1, arXiv:1404.7483. This input concerns only schemes.
There are no sheaves or ramification conditions in it. -/
axiom ClassicalInput.formal_parameter (A : Curve k) : Nonempty (Parameter A)

variable {A : Curve k} (t : Parameter A)

/-- Monodromy of the original line restricted along the puncture of
the chosen formal coordinate. -/
def diskChar (D : Line A.puncture B) :=
  monodromy (Punctured k[X]) B (pull t.punctured D)

/-- The finite abelian form of local reciprocity. As in Tate, Number
theoretic background, §§1.1, 1.4.1, the topological abelianization of
W maps isomorphically to Fˣ. Restrict a finite character of the étale
fundamental group of Spec F to W. Our recMap is inverse *geometric*
reciprocity. No parameter or family occurs here. -/
axiom ClassicalInput.finite_reciprocity {B : Type} [CommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] [Finite B]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (χ : Character (geometricPoint (RingHom.id F)) B) :
    ∃ f : Fˣ →* B, ∀ w : W F,
      χ.val (galoisLoop (RingHom.id F) w.val) = f (recMap F w)

variable {K : Type} [Field K] [Finite K]

theorem fibre_exists (D : Line A.puncture B) (y : k[X] →+* K) :
    ∃ f : K⸨X⸩ˣ →* B, ∀ w : W K⸨X⸩,
      (diskChar t D).val (germ y w) = f (recMap K⸨X⸩ w) := by
  let χ := diskChar t D
  let u := RingHom.id K⸨X⸩
  obtain ⟨f,hf⟩ := finite_reciprocity K⸨X⸩ (χ.pull (specialize y) (geometricPoint u))
  refine ⟨f, fun w => ?_⟩
  rw [← hf]
  letI := (specialize y).toAlgebra
  let p := (path_exists (AffineEtale.genericPoint (Punctured k[X]))
    ((geometricPoint u).over (Punctured k[X]))).some
  change χ.val _ = χ.val (Loop.transport p
    (Loop.restrict (Punctured k[X]) (geometricPoint u) (galoisLoop u w.val)))
  rw [restrict_galois]
  exact Loop.transport_independent χ.val _ _ _

def fibre (D : Line A.puncture B) (y : k[X] →+* K) : K⸨X⸩ˣ →* B :=
  (fibre_exists t D y).choose

theorem fibre_spec (D : Line A.puncture B) (y : k[X] →+* K) (w : W K⸨X⸩) :
    (diskChar t D).val (germ y w) = fibre t D y (recMap K⸨X⸩ w) :=
  (fibre_exists t D y).choose_spec w

theorem fibre_reduces {D : Line A.puncture B} {E : Line A.puncture C} {r : B →* C}
    (h : Reduces r D E) (y : k[X] →+* K) (u : K⸨X⸩ˣ) :
    fibre t E y u = r (fibre t D y u) := by
  obtain ⟨w,rfl⟩ := (reciprocity K⸨X⸩).1 u
  have hf : (diskChar t E).val = r.comp (diskChar t D).val :=
    (monodromy_change r _ _).mp (h.pullback t.punctured)
  rw [← fibre_spec, ← fibre_spec, hf, MonoidHom.comp_apply]

variable [Finite k] [CharP k 3]

/-- The common rank-one Swan bound in local reciprocity coordinates.
It suffices that this bound hold over all finite field points. -/
def Bounded (D : Line A.puncture B) (c : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
    ∀ u ∈ unitFiltration K⸨X⸩ (c+1), fibre t D y u = 1

/-- Geometric Frobenius of a scheme-valued line at a finite-field point. -/
def trace (D : Line X B) (x : Aff K ⟶ X) : B :=
  (monodromy K B (pull x D)).value (RingHom.id K)

theorem trace_affine [IsDomain R] (D : Line (Aff R) B) (x : R →+* K) :
    trace D (mapSpec x) = (monodromy R B D).value x := by
  rw [trace,monodromy_pull,Character.value_pull,RingHom.id_comp]

theorem trace_pull (a : Y ⟶ X) (D : Line X B) (x : Aff K ⟶ Y) :
    trace (pull a D) x = trace D (x ≫ a) := by
  rw [trace,pull_comp,trace]

/-- Uniqueness for *torsors*, by the local proof of affine-line detection. -/
theorem line_ext (L M : Line (Aff k[X]) B)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      trace L (mapSpec y) = trace M (mapSpec y)) : L = M := by
  apply (monodromy k[X] B).injective
  apply DirectCheck.Checked.Fourier.RelativeBasis.unique
  intro K _ _ _ y
  rw [← trace_affine,← trace_affine,h K y]

/-- Lemma 11.3. Input g is any invertible relative Laurent series.
RelativeBasis.exists_specialized_unit gives its uniform signed order
and unit part, with no positivity requirement. -/
theorem evaluation (D : Line A.puncture B) {c : ℕ} (h : Bounded t D c)
    (g : (Punctured k[X])ˣ) :
    ∃! L : Line (Aff k[X]) B, ∀ (K : Type) [Field K] [Finite K] [CharP K 3]
      (y : k[X] →+* K),
      trace L (mapSpec y) = fibre t D y (Units.map (specialize y).toMonoidHom g) := by
  obtain ⟨χ,hχ⟩ := DirectCheck.Checked.Fourier.RelativeBasis.evaluate
    (diskChar t D) (fun _ _ _ _ => fibre t D) (fun _ _ _ _ => fibre_spec t D) c h g
  let L := (monodromy k[X] B).symm χ
  have hv (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :
      trace L (mapSpec y) = fibre t D y (Units.map (specialize y).toMonoidHom g) := by
    rw [trace_affine,show monodromy k[X] B L = χ from Equiv.apply_symm_apply _ _]
    exact (hχ K y).symm
  refine ⟨L,hv,?_⟩
  intro M hM
  exact line_ext M L fun K _ _ _ y => (hM K y).trans (hv K y).symm

variable {D : Line A.puncture B} {c : ℕ} (h : Bounded t D c) (g : (Punctured k[X])ˣ)
include h

def ev (h : Bounded t D c) (g : (Punctured k[X])ˣ) : Line (Aff k[X]) B :=
  (evaluation t D h g).exists.choose

theorem ev_trace [CharP K 3] (y : k[X] →+* K) :
    trace (ev t h g) (mapSpec y) = fibre t D y (Units.map (specialize y).toMonoidHom g) :=
  (evaluation t D h g).exists.choose_spec K y

theorem ev_mul (g' : (Punctured k[X])ˣ) :
    monodromy k[X] B (ev t h (g*g')) =
      (monodromy k[X] B (ev t h g)).tensor (monodromy k[X] B (ev t h g')) := by
  apply DirectCheck.Checked.Fourier.RelativeBasis.unique
  intro K _ _ _ y
  rw [Character.value_tensor,← trace_affine,← trace_affine,← trace_affine,
    ev_trace,ev_trace,ev_trace,map_mul,map_mul]

theorem ev_jet (g' : (Punctured k[X])ˣ)
    (hj : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      Units.map (specialize y).toMonoidHom (g / g') ∈ unitFiltration K⸨X⸩ (c+1)) :
    ev t h g = ev t h g' := by
  apply line_ext
  intro K _ _ _ y
  rw [ev_trace,ev_trace]
  have hh := h K y _ (hj K y)
  rwa [map_div,map_div,div_eq_one] at hh

/-- The pullback has the stated Frobenius on every finite point of
every parameter scheme. No connectedness or integrality is assumed. -/
theorem evaluation_base_change (a : X ⟶ Aff k[X]) [CharP K 3]
    (x : Aff K ⟶ X) (y : k[X] →+* K) (hy : x ≫ a = mapSpec y) :
    trace (pull a (ev t h g)) x = fibre t D y (Units.map (specialize y).toMonoidHom g) := by
  rw [trace_pull,hy,ev_trace]

theorem evaluation_reduces {E : Line A.puncture C} {r : B →* C} (hr : Reduces r D E)
    {d : ℕ} (h' : Bounded t E d) :
    Reduces r (ev t h g) (ev t h' g) := by
  apply (monodromy_change _ _ _).mpr
  let L := monodromy k[X] B (ev t h g)
  let M : Character (AffineEtale.genericPoint k[X]) C :=
    ⟨r.comp L.val,(show Continuous r from continuous_of_discreteTopology).comp L.property⟩
  refine congrArg Subtype.val (DirectCheck.Checked.Fourier.RelativeBasis.unique _ M ?_)
  intro K _ _ _ y
  change _ = r (L.value y)
  unfold L
  rw [← trace_affine,← trace_affine,ev_trace,ev_trace,fibre_reduces t hr]

omit h

section Base

private theorem galois_value {F : Type} [Field F] [IsDomain R] (D : Line (Aff R) B)
    (u : R →+* F) (w : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (monodromy F B (pull (mapSpec u) D)).val
      (Loop.transport (path_exists _ (geometricPoint (RingHom.id F))).some
        (galoisLoop (RingHom.id F) w)) =
    (monodromy R B D).val (Loop.transport (path_exists _ (geometricPoint u)).some
      (galoisLoop u w)) := by
  rw [monodromy_pull]
  letI := u.toAlgebra
  let p := (path_exists (AffineEtale.genericPoint R) ((AffineEtale.genericPoint F).over R)).some
  let q := (path_exists (AffineEtale.genericPoint F) (geometricPoint (RingHom.id F))).some
  change (monodromy R B D).val (Loop.transport p (Loop.restrict R _
    (Loop.transport q (galoisLoop (RingHom.id F) w)))) = _
  rw [Loop.restrict_transport,restrict_galois,Loop.transport_trans]
  exact Loop.transport_independent (monodromy R B D).val _ _ _

omit [Finite k] [CharP k 3] in
/-- At a geometric generic point of a vertical trait one obtains
precisely the Galois character of the original scheme-theoretic pullback. -/
theorem trait_action (D : Line A.puncture B) (y : k[X] →+* K) (w : W K⸨X⸩) :
    fibre t D y (recMap K⸨X⸩ w) =
      (monodromy K⸨X⸩ B (pull (mapSpec (specialize y) ≫ t.punctured) D)).val
        (Loop.transport (path_exists _ (geometricPoint (RingHom.id K⸨X⸩))).some
          (galoisLoop (RingHom.id K⸨X⸩) w.val)) := by
  rw [← fibre_spec,← pull_comp,galois_value]
  rfl

private theorem map_unit (a : R →+* S) :
    IsUnit (((algebraMap S⟦X⟧ (Punctured S)).comp (PowerSeries.map a)) PowerSeries.X) := by
  rw [RingHom.comp_apply, PowerSeries.map_X]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- Coefficient substitution on the punctured disk. -/
def diskMap (a : R →+* S) : Punctured R →+* Punctured S :=
  IsLocalization.Away.lift PowerSeries.X (map_unit a)

omit [Finite K] in
theorem specialize_diskMap (a : R →+* S) (y : S →+* K) :
    (specialize y).comp (diskMap a) = specialize (y.comp a) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧))
  apply RingHom.ext
  intro p
  change specialize y (diskMap a (algebraMap R⟦X⟧ (Punctured R) p)) = _
  rw [diskMap, IsLocalization.Away.lift_eq _ (map_unit a),RingHom.comp_apply,specialize_apply,
      RingHom.comp_apply,specialize_apply,PowerSeries.map_comp]
  rfl

variable {l : Type} [Field l] {A' : Curve l} (s : Parameter A') (a : k[X] →+* l[X])
  {E : Line A'.puncture B}
  (hpull : pull s.punctured E = pull (mapSpec (diskMap a)) (pull t.punctured D))

include hpull in
omit [Finite k] [CharP k 3] in
theorem fibre_pull (y : l[X] →+* K) (u : K⸨X⸩ˣ) :
    fibre s E y u = fibre t D (y.comp a) u := by
  obtain ⟨w,rfl⟩ := (reciprocity K⸨X⸩).1 u
  have hs : mapSpec (specialize y) ≫ mapSpec (diskMap a) = mapSpec (specialize (y.comp a)) := by
    unfold mapSpec
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,specialize_diskMap]
  rw [trait_action,trait_action,← pull_comp,hpull,pull_comp,hs,pull_comp]

variable [Finite l] [CharP l 3]

include hpull in
omit [Finite k] [CharP k 3] [Finite l] [CharP l 3] in
theorem bounded_pull (hc : Bounded t D c) : Bounded s E c := by
  intro K _ _ _ y u hu
  rw [fibre_pull t s a hpull]
  exact hc K _ _ hu

include hpull in
/-- Recompute the evaluation on a changed affine line, in particular
after any finite extension of the constant field. The resulting class
is the pullback of the original line. The only comparison required is
that the *input* on the puncture be the pulled-back sheaf. -/
theorem evaluation_constants (hc : Bounded t D c) :
    ev s (bounded_pull t s a hpull hc) (Units.map (diskMap a).toMonoidHom g) =
      pull (mapSpec a) (ev t hc g) := by
  apply line_ext
  intro K _ _ _ y
  have hs : mapSpec y ≫ mapSpec a = mapSpec (y.comp a) := by
    unfold mapSpec
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  rw [trace_pull,hs,ev_trace,ev_trace,fibre_pull t s a hpull]
  apply congrArg (fibre t D (y.comp a))
  apply Units.ext
  change specialize y (diskMap a (g : Punctured k[X])) = specialize (y.comp a) (g : Punctured k[X])
  rw [← specialize_diskMap]
  rfl

end Base

section Laurent
open HahnSeries

/-- As order zero is also the library's order of the *zero* series,
the nonvanishing part of a finite constant valuation is explicit. -/
def ConstantOrder (G : k[X]⸨X⸩) (j : ℤ) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (y : k[X] →+* K),
    WittLift.map y G ≠ 0 ∧ (WittLift.map y G).order = j

omit [CharP k 3] in
theorem unit_of_constant_order {G : k[X]⸨X⸩} {j : ℤ} (ho : ConstantOrder G j) :
    IsUnit G := by
  have hj (K : Type) [Field K] [Finite K] (y : k[X] →+* K) : y (G.coeff j) ≠ 0 := by
    rw [← WittLift.map_coeff, ← (ho K y).2]
    exact mt coeff_order_eq_zero.mp (ho K y).1
  have hn : G.coeff j ≠ 0 := by
    intro hz
    exact hj k (Polynomial.evalRingHom 0) (by rw [hz,map_zero])
  have he : G.order = j := by
    refine (order_le_of_coeff_ne_zero hn).eq_of_not_lt ?_
    intro hlt
    have hg : G.coeff G.order ≠ 0 := mt coeff_order_eq_zero.mp
      (fun hz => hn (by rw [hz,coeff_zero]))
    obtain ⟨K,_,_,y,_,hy⟩ := AffineEtale.Local.open_point _ hg
      ((G.coeff G.order).natDegree + 1) (by omega)
    apply hy
    rw [← WittLift.map_coeff]
    exact coeff_eq_zero_of_lt_order (hlt.trans_eq (ho K y).2.symm)
  rw [isUnit_iff_coeff_order,he]
  by_contra hu
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  letI : Fact (Irreducible p) := ⟨hp⟩
  letI : Module.Finite k (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
  letI : Finite (AdjoinRoot p) := Module.finite_of_finite k
  exact hj _ (AdjoinRoot.mk p) (AdjoinRoot.mk_eq_zero.mpr hd)

/-- For every smooth relative curve the same parameter works for all
finite lines, all bounds and all constant-order Laurent series, including
those of negative valuation. The right side uses the actual specialized
Laurent series. -/
theorem evaluation_family (A : Curve k) :
    ∃ z : Parameter A, ∀ (D : Line A.puncture B) (c : ℕ), Bounded z D c →
      ∀ (G : k[X]⸨X⸩) (j : ℤ) (ho : ConstantOrder G j),
      ∃! L : Line (Aff k[X]) B, ∀ (K : Type) [Field K] [Finite K] [CharP K 3]
        (y : k[X] →+* K),
        trace L (mapSpec y) = fibre z D y (Units.mk0 _ (ho K y).1) := by
  obtain ⟨z⟩ := formal_parameter A
  refine ⟨z,?_⟩
  intro D c hc G j ho
  let u := (unit_of_constant_order ho).unit
  have hu : (u : k[X]⸨X⸩) = G := (unit_of_constant_order ho).unit_spec
  have hv (K : Type) [Field K] [Finite K] (y : k[X] →+* K) :
      Units.map (specialize y).toMonoidHom (toDisk u) = Units.mk0 _ (ho K y).1 := by
    rw [specialize_toDisk]
    apply Units.ext
    exact congrArg (WittLift.map y) hu
  refine ⟨ev z hc (toDisk u),?_,?_⟩
  · intro K _ _ _ y
    rw [ev_trace,hv]
  · intro M hm
    apply line_ext
    intro K _ _ _ y
    rw [ev_trace,hv]
    exact hm _ y

end Laurent

/-- The signed substitution vⁿ = −z over the original parameter. -/
abbrev signed (k : Type) [Field k] [CharP k 3] (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n) :=
  substMap n hn (-1 : k[X]⟦X⟧) isUnit_one.neg (invertible_degree _ n hp)

omit [Finite k] in
theorem signed_base (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n) :
    mapSpec (signed k n hn hp) ≫ t.punctured ≫ A.j ≫ A.p =
      diskOpen k[X] ≫ mapSpec PowerSeries.C := by
  rw [← Category.assoc t.punctured,t.comm,Category.assoc,t.base]
  unfold mapSpec diskOpen
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, signed, substMap_apply,PowerSeries.subst_C]
  rfl


omit [Finite k] in
private theorem signed_germ (D : Line A.puncture B) (n : ℕ) (hn : 0 < n)
    (hp : ¬ 3 ∣ n) [CharP K 3] (y : k[X] →+* K) (w : W K⸨X⸩) :
    ((diskChar t D).pull (signed k n hn hp) (AffineEtale.genericPoint (Punctured k[X]))).val
        (germ y w) =
      fibre t D y (normUnits K⸨X⸩ (SymbolExtension K n hn) (recMap K⸨X⸩ w)) := by
  letI := symbol_separable K n hn hp
  exact (germ_kummer (diskChar t D) n hn hp y w).trans (by
    rw [fibre_spec,recMap_inclusion]
    rfl)

set_option maxHeartbeats 1200000 in
/-- Any even signed Kummer degree allowing an extension gives the same
restriction. This compares the isomorphism classes on the original
parameter scheme, hence also their pullbacks to any other scheme. -/
theorem tame_independent (ht : Bounded t D 0) (n : ℕ) (hn : 0 < n)
    (hv : Even n) (hp : ¬ 3 ∣ n) (M : Line (Aff k[X]⟦X⟧) B)
    (hM : pull (diskOpen k[X]) M = pull (mapSpec (signed k n hn hp)) (pull t.punctured D)) :
    pull (zeroSection k[X]) M = ev t ht (diskParameter k[X]) := by
  have hL := congrArg (monodromy (Punctured k[X]) B) hM
  rw [diskOpen,monodromy_pull,monodromy_pull] at hL
  let L := monodromy k[X]⟦X⟧ B M
  apply line_ext
  intro K _ _ _ y
  have he := RelativeBasis.Classical.trait L L.finite_range y (atParameter K) (atParameter_ord K)
  have hpull : L.pull (algebraMap k[X]⟦X⟧ (Punctured k[X])) (AffineEtale.genericPoint _) =
      (diskChar t D).pull (signed k n hn hp) (AffineEtale.genericPoint _) := hL
  rw [hpull,signed_germ,atParameter_rec] at he
  rw [ev_trace,specialize_diskParameter,trace_affine,zeroSection,monodromy_pull,
    Character.value_pull]
  exact he.symm.trans (congrArg (fibre t D y) (symbol_norm K n hn hv))

set_option maxHeartbeats 1200000 in
theorem tame_extension (ht : Bounded t D 0) :
    ∃ (n : ℕ) (hn : 0 < n) (_ : Even n) (hp : ¬ 3 ∣ n)
      (M : Line (Aff k[X]⟦X⟧) B),
      pull (diskOpen k[X]) M = pull (mapSpec (signed k n hn hp)) (pull t.punctured D) ∧
      pull (zeroSection k[X]) M = ev t ht (diskParameter k[X]) := by
  let χ := diskChar t D
  obtain ⟨n,hn,hv,hp,hkill⟩ := uniform_kummer χ (by
    intro K _ _ _ y w hw
    rw [show χ = diskChar t D from rfl,fibre_spec,ht K y _ hw])
  let P := χ.pull (signed k n hn hp) (AffineEtale.genericPoint (Punctured k[X]))
  obtain ⟨L,hL⟩ := local_extend_vertical P (by
    intro K _ _ _ y w hw
    unfold P χ
    rw [signed_germ]
    refine symbol_unramified_map K n hn hp (fibre t D y) ?_ _ hw
    intro u hu
    obtain ⟨v,rfl⟩ := (reciprocity K⸨X⸩).1 u
    rw [← fibre_spec]
    exact hkill K y v hu)
  let M := (monodromy k[X]⟦X⟧ B).symm L
  have hm : monodromy k[X]⟦X⟧ B M = L := Equiv.apply_symm_apply _ _
  have ho : pull (diskOpen k[X]) M = pull (mapSpec (signed k n hn hp)) (pull t.punctured D) := by
    apply (monodromy (Punctured k[X]) B).injective
    rw [diskOpen,monodromy_pull,monodromy_pull,hm]
    exact hL
  exact ⟨n,hn,hv,hp,M,ho,tame_independent t ht n hn hv hp M ho⟩

/-- Universal form of restriction along the section. One can use the
cartesian base change of the whole disk, or map a completed disk over
the new base into it. The extension and its restriction pull back
simultaneously, with no appeal to detection on the new base. -/
theorem tame_symbol (ht : Bounded t D 0) :
    ∃ (L : Line (Aff k[X]) B) (n : ℕ) (hn : 0 < n) (_ : Even n) (hp : ¬ 3 ∣ n)
      (M : Line (Aff k[X]⟦X⟧) B),
      (∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        trace L (mapSpec y) = fibre t D y (parameterUnit K)) ∧
      pull (diskOpen k[X]) M = pull (mapSpec (signed k n hn hp)) (pull t.punctured D) ∧
      pull (zeroSection k[X]) M = L ∧
      ∀ (T V U : Scheme.{0}) (a : T ⟶ Aff k[X]) (b : V ⟶ Aff k[X]⟦X⟧)
        (d : U ⟶ Aff (Punctured k[X])) (s : T ⟶ V) (j : U ⟶ V),
        s ≫ b = a ≫ zeroSection k[X] → j ≫ b = d ≫ diskOpen k[X] →
        pull s (pull b M) = pull a L ∧
        pull j (pull b M) = pull (d ≫ mapSpec (signed k n hn hp) ≫ t.punctured) D := by
  obtain ⟨n,hn,hv,hp,M,ho,hs⟩ := tame_extension t ht
  refine ⟨ev t ht (diskParameter k[X]),n,hn,hv,hp,M,?_,ho,hs,?_⟩
  · intro K _ _ _ y
    rw [ev_trace,specialize_diskParameter]
  intro T V U a b d s j h₀ h₁
  constructor
  · rw [pull_comp,h₀,← pull_comp,hs]
  · rw [pull_comp,h₁,← pull_comp,ho,pull_comp,pull_comp,Category.assoc]

section Coefficients

variable {G : ℕ → Type} [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, DiscreteTopology (G i)] [∀ i, Finite (G i)] (r : ∀ i, G (i+1) →* G i)
  (F : ∀ i, Line A.puncture (G i))
  (hr : ∀ i, Reduces (r i) (F (i+1)) (F i))

include hr in
/-- Integral lines as compatible finite systems, for example with
G i = (𝒪/𝔪^(i+1))ˣ. The map of torsors in each transition is part of
the proposition Reduces. Since the indices form a chain, one can choose
all adjacent maps and compose them. There is no common Kummer exponent
assumption across the levels. -/
theorem evaluation_adic (hb : ∀ i, Bounded t (F i) c) :
    ∃ L : ∀ i, Line (Aff k[X]) (G i),
      (∀ i, Reduces (r i) (L (i+1)) (L i)) ∧
      (∀ (T : Scheme.{0}) (a : T ⟶ Aff k[X]) (i : ℕ),
        Reduces (r i) (pull a (L (i+1))) (pull a (L i))) ∧
      (∀ (T : Scheme.{0}) (a : T ⟶ Aff k[X]) (i : ℕ)
        (K : Type) [Field K] [Finite K] [CharP K 3] (x : Aff K ⟶ T)
        (y : k[X] →+* K), x ≫ a = mapSpec y →
        trace (pull a (L i)) x = fibre t (F i) y (Units.map (specialize y).toMonoidHom g)) ∧
      ∀ i, (monodromy k[X] (G i) (L i)).val =
        (r i).comp (monodromy k[X] (G (i+1)) (L (i+1))).val := by
  let L := fun i => ev t (hb i) g
  have hL (i : ℕ) : Reduces (r i) (L (i+1)) (L i) :=
    evaluation_reduces t (hb (i+1)) g (hr i) (hb i)
  exact ⟨L,hL,fun _ a i => (hL i).pullback a,
    fun _ a i _ _ _ _ x y => evaluation_base_change t (hb i) g a x y,
    fun i => (monodromy_change _ _ _).mp (hL i)⟩

include hr in
theorem tame_adic (ht : ∀ i, Bounded t (F i) 0) :
    ∃ L : ∀ i, Line (Aff k[X]) (G i),
      (∀ i, Reduces (r i) (L (i+1)) (L i)) ∧
      (∀ (T : Scheme.{0}) (a : T ⟶ Aff k[X]) (i : ℕ),
        Reduces (r i) (pull a (L (i+1))) (pull a (L i))) ∧
      (∀ i (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        trace (L i) (mapSpec y) = fibre t (F i) y (parameterUnit K)) ∧
      ∀ i, ∃ (n : ℕ) (hn : 0 < n) (_ : Even n) (hp : ¬ 3 ∣ n)
        (M : Line (Aff k[X]⟦X⟧) (G i)),
        pull (diskOpen k[X]) M = pull (mapSpec (signed k n hn hp)) (pull t.punctured (F i)) ∧
        pull (zeroSection k[X]) M = L i := by
  let L := fun i => ev t (ht i) (diskParameter k[X])
  have hL (i : ℕ) : Reduces (r i) (L (i+1)) (L i) :=
    evaluation_reduces t (ht (i+1)) (diskParameter k[X]) (hr i) (ht i)
  refine ⟨L,hL,fun _ a i => (hL i).pullback a,?_,fun i => tame_extension t (ht i)⟩
  intro i K _ _ _ y
  unfold L
  rw [ev_trace,specialize_diskParameter]

end Coefficients

end
end GL3LLC.Fourier.RelativeSection
