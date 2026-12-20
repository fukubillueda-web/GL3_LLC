import GL3LLC.LocalGeometricFamily
import GL3LLC.LocalRelativeSections

/-!
# Geometric parameter changes in Proposition 11.5

For each of the two determinant quotients construct the finite étale
frame torsors at every coefficient level on the original punctured
neighbourhood. Their pullbacks are defined on arbitrary schemes. On
integral affine charts we identify their monodromy with that of the
reduced determinant matrices. As before the Weil scalar is kept apart.
-/
open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial PowerSeries GL3LLC.CloseFields GL3LLC.Fourier
open AlgebraicGeometry CategoryTheory
namespace GL3LLC.Fourier.Geometry.Adic
open AffineEtale RelativeBasis
open RelativeSection (Aff mapSpec Reduces)
open RelativeSection.ClassicalInput
noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ℓ ≠ 3)] {ι : ℂ ≃+* PadicAlgCl ℓ}
  {k : Type} [Field k]
  {B R S : Type} [CommRing B] [CommRing R] [CommRing S]
  {X Y : Scheme.{0}}

namespace Change.Frame
variable {H : Sheaf ι k} {M : Line k} (P : Frame H M)

theorem transport (r : P.O →+* R) (f : k[X] →+* B) {x y : Point (Punctured B)}
    (p : AffineEtale.Path x y) (w : Loop y) :
    P.reduction r f x (Loop.transport p w) = P.reduction r f y w := by
  have h : P.value (RingHom.id P.O) f x (Loop.transport p w) =
      P.value (RingHom.id P.O) f y w := by
    apply (show Function.Injective P.O.subtype from Subtype.val_injective)
    rw [P.lift_value,P.lift_value,pull_transport]
  exact Units.ext (congrArg r h)

abbrev base (k : Type) [Field k] := Aff (Punctured k[X])

variable [Finite R] [TopologicalSpace Rˣ] [DiscreteTopology Rˣ]
  [Finite S] [TopologicalSpace Sˣ] [DiscreteTopology Sˣ]

def torsor (r : P.O →+* R) : RelativeSection.Line (base k) Rˣ :=
  (monodromy (Punctured k[X]) Rˣ).symm
    ⟨_,(P.reduction_lc r (RingHom.id _) (genericPoint _)).continuous⟩

theorem torsor_spec (r : P.O →+* R) :
    (monodromy (Punctured k[X]) Rˣ (P.torsor r)).val =
      P.reduction r (RingHom.id _) (genericPoint _) := by
  rw [torsor,Equiv.apply_symm_apply]

theorem torsor_change (r : P.O →+* R) (s : R →+* S) :
    Reduces (Units.map s.toMonoidHom) (P.torsor r) (P.torsor (s.comp r)) := by
  rw [monodromy_change,torsor_spec,torsor_spec,reduction_change]

theorem scheme_change (r : P.O →+* R) (s : R →+* S) (a : X ⟶ base k) (b : Y ⟶ X) :
    Reduces (Units.map s.toMonoidHom)
      (RelativeSection.pull b (RelativeSection.pull a (P.torsor r)))
      (RelativeSection.pull (b ≫ a) (P.torsor (s.comp r))) := by
  rw [RelativeSection.pull_comp]
  exact (P.torsor_change r s).pullback _

theorem chart_spec [IsDomain B] (r : P.O →+* R) (f : k[X] →+* B) :
    (monodromy (Punctured B) Rˣ (RelativeSection.pull (mapSpec (disk f)) (P.torsor r))).val =
      P.reduction r f (genericPoint _) := by
  rw [monodromy_pull]
  apply MonoidHom.ext
  intro w
  let x := genericPoint (Punctured B)
  let q := (path_exists (genericPoint (Punctured k[X])) (imagePoint (disk f) x)).some
  change (monodromy _ _ (P.torsor r)).val (Loop.transport q (restrict (disk f) x w)) = _
  rw [P.torsor_spec,P.transport]
  exact DFunLike.congr_fun (P.reduction_pull r (RingHom.id _) f x) w

/-- On any parameter chart the geometric line is the pullback of
the original frame torsor, even if the chart is nonreduced. -/
def chartLine (r : P.O →+* R) (f : k[X] →+* B) :=
  RelativeSection.pull (mapSpec (disk f)) (P.torsor r)

theorem chart_comp {C : Type} [CommRing C] (r : P.O →+* R) (f : k[X] →+* B)
    (g : B →+* C) :
    RelativeSection.pull (mapSpec (disk g)) (P.chartLine r f) = P.chartLine r (g.comp f) := by
  unfold chartLine
  rw [RelativeSection.pull_comp,← disk_comp]
  have e : mapSpec (disk g) ≫ mapSpec (disk f) = mapSpec ((disk g).comp (disk f)) := by
    change _ = Spec.map (CommRingCat.ofHom (disk f) ≫ CommRingCat.ofHom (disk g))
    rw [Spec.map_comp]
  rw [e]

end Change.Frame

open Change Geometric LocalWeil CubicInductionConstant MonomialInduction LaurentConstants
open CubicResidueData WittPolar

def HasFrames (H : Sheaf ι k) (M : Line k) : Prop :=
  ∃ P : Frame H M,
    ∀ (R : Type) [CommRing R] [Finite R] [TopologicalSpace Rˣ] [DiscreteTopology Rˣ]
      (r : P.O →+* R),
      (∀ (B : Type) [CommRing B] [IsDomain B] (f : k[X] →+* B),
        (monodromy (Punctured B) Rˣ (P.chartLine r f)).val =
          P.reduction r f (genericPoint _)) ∧
      (∀ (B C : Type) [CommRing B] [CommRing C] (f : k[X] →+* B) (g : B →+* C),
        RelativeSection.pull (mapSpec (disk g)) (P.chartLine r f) = P.chartLine r (g.comp f)) ∧
      (∀ (B : Type) [CommRing B] (f : k[X] →+* B) (x : Point (Punctured B)) (w : Loop x),
        P.O.subtype (P.integral f x w) = (pull (quotient H M) f x w : ℂ) ∧
        (P.reduction r f x w : R) = P.value r f x w) ∧
      ∀ (S : Type) [CommRing S] [Finite S] [TopologicalSpace Sˣ] [DiscreteTopology Sˣ]
        (s : R →+* S) (X Y : Scheme.{0}) (a : X ⟶ Frame.base k) (b : Y ⟶ X),
        Reduces (Units.map s.toMonoidHom)
          (RelativeSection.pull b (RelativeSection.pull a (P.torsor r)))
          (RelativeSection.pull (b ≫ a) (P.torsor (s.comp r)))

theorem hasFrames {H : Sheaf ι k} {M : Line k} {F : Fourier.Family k} {b : ℕ}
    (u : Universal H M F b) : HasFrames H M := by
  obtain ⟨P,hP⟩ := u.2.2.2
  exact ⟨P,fun _ _ _ _ _ r => ⟨fun _ _ _ f => P.chart_spec r f,
    fun _ _ _ _ f g => P.chart_comp r f g,
    fun B _ f x => ((hP B f _ r).1 x).2.1,
    fun _ _ _ _ _ s _ _ => P.scheme_change r s⟩⟩

variable [Finite k] [CharP k 3]

theorem proposition_11_5_torsors (ι : ℂ ≃+* PadicAlgCl ℓ) (D : Deformation k)
    (ν : ContinuousQuasiChar k⸨X⸩) :
    ∃ (T : Fixed k) (H J : Sheaf ι k) (M N : Line k),
      First D T H ∧ Second D ν T H J ∧
      FixedDet M T ∧ FixedDet N (fun K _ _ _ f => (twistFixed ν T K f).map Piece.fromZero) ∧
      Universal H M D.determinantFamily (D.m / 3) ∧ Universal J N (secondCharacters D ν) 0 ∧
      HasFrames H M ∧ HasFrames J N ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        LocalWeil.Irreducible K⸨X⸩ (D.fiber y).rep ∧
        (sigmaPiece D y).rank = 3 ∧ (sigmaPiece D y).ram = D.m ∧
        (twistedPiece D ν y).ram = D.S ν ∧
        (twistedPiece D ν y).fromZero.rank = 3 + D.S ν ∧
        sw (D.determinantFamily K y) ≤ D.m / 3 ∧
        QuasiCharTrivialOnUnitFiltration K⸨X⸩ (secondCharacters D ν K y) 1 := by
  obtain ⟨T,H,J,M,N,h,i,j,k',u,v,hf⟩ := proposition_11_5_geometric ι D ν
  exact ⟨T,H,J,M,N,h,i,j,k',u,v,hasFrames u,hasFrames v,hf⟩

end
end GL3LLC.Fourier.Geometry.Adic

assert_no_sorry GL3LLC.Fourier.Geometry.Adic.proposition_11_5_torsors
