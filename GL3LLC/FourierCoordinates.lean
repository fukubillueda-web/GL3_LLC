import GL3LLC.FieldSquareFactors
import GL3LLC.FieldSquareNormalized
import GL3LLC.LaurentFieldCoordinates
import GL3LLC.FourierEqualComparison

/-!
# Fourier comparison in arbitrary equal-characteristic coordinates

Choose the parameter of the base field first. In each cubic presentation
the coordinate of the extension is allowed to vary. The determinant and
local factors are independent of this latter choice.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier
open AffineEtale RankThree GodementJacquet Section17Supercuspidal CompactInducedLine
open WittPolar LaurentEmbedding LaurentEmbedding.Extension

noncomputable section

open CloseFields CubicResidueData AutomorphicCubic

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP F 3]
  (t : Fˣ) (ht : ord F (t : F) = 1)

local notation "k" => ResidueField F

local instance charResidue : CharP k 3 :=
  CharP.of_ringHom_of_ne_zero (residueMap F) 3 (by decide)

def coordinates : LocalIdentification k⸨X⸩ F :=
  ⟨laurentCoordinates F (t : F) ht, laurentCoordinates_ord F (t : F) ht⟩

def coordinatePsi := (coordinates F t ht).psi (laurentPsi k)

theorem coordinatePsi_exp (x : k⸨X⸩) :
    ((coordinatePsi F t ht).character ((coordinates F t ht).e x) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I *
        (ResidualCharThree.absoluteTraceThree k (x.coeff 0)).val / 3) := by
  rw [coordinatePsi,LocalIdentification.psi_map,laurentPsi_exp]

theorem coordinatePsi_conductor : (coordinatePsi F t ht).conductor = -1 :=
  (coordinates F t ht).conductor (ringChar.eq _ 3) _ (laurentPsi_conductor k)

theorem coordinatePsi_normalized : NormalizedPsi F (coordinatePsi F t ht) :=
  (coordinates F t ht).normalized _ (laurentPsi_normalized k)

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (d : Module.finrank F E = 3) (f : residueDegree F E = 1)
  (p : ringOfIntegers E) (hπ : (ValuativeRel.valuation E).IsUniformizer (p : E))
  (m : ℕ) (hp : ¬ 3 ∣ m) (β : E) (hβ : ord E β = ↑(-(m : ℤ)))
  (ξ : ContinuousQuasiChar E)
  (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (ha : Adapted F E d f p hπ (coordinatePsi F t ht) m β ξ I χ)
  (A : Auto F) (hi : IsInduced I χ A.rep)

include hβ ha hi

theorem comparison_in_coordinates
    (b : LocalIdentification k⸨X⸩ E)
    (T : k⸨X⸩) (hT : 0 < T.order) (c : kˣ) (h3 : T.order = 3)
    (hprod : T * b.e.symm β = criticalB m c)
    (hc : ∀ x, b.e (embed T hT x) = algebraMap F E ((coordinates F t ht).e x)) :
    let Γ := gamma m hp (b.e.symm β) (product_ne_zero T m c _ hprod) (b.pull ξ)
    ∃ hΓ : sw Γ = m,
      let R := (coordinates F t ht).weil (parameter m hp c Γ hΓ)
      R.det = pullLine F E ξ ∧ Match (coordinatePsi F t ht) A.cls R.cls := by
  let a := coordinates F t ht
  let B := b.e.symm β
  let e : LocalIdentification (Extension T hT) E :=
    ⟨(identify T hT).symm.trans b.e, b.order⟩
  let y := identify T hT B
  have hy : e.e y = β := b.e.apply_symm_apply β
  have h : ∀ x, e.e (algebraMap k⸨X⸩ (Extension T hT) x) = algebraMap F E (a.e x) := hc
  have hK : residueCharacteristic k⸨X⸩ = 3 := ringChar.eq _ 3
  have hF : residueCharacteristic F = 3 := ringChar.eq _ 3
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => hp (hz.symm ▸ dvd_zero 3)
  have hv : ord (Extension T hT) y = ↑(-(m : ℤ)) := by rw [← e.order,hy,hβ]
  have had : Adapted F E d f p hπ (a.psi (laurentPsi k)) m (e.e y) ξ I χ := hy.symm ▸ ha
  obtain ⟨J,η,hJ⟩ := FieldSquare.adapted a e h (cubic_degree T hT h3) (residue T hT)
    d f (uniformizer T hT) (uniformizer_isUniformizer T hT) p hπ
    (laurentPsi k) (laurentPsi_conductor k) hK hF m hm hp y hv ξ I χ had
  obtain ⟨hΓ,hs,hω,hM⟩ := laurent_comparison T hT h3 m hp c B hprod (b.pull ξ) J η hJ
  refine ⟨hΓ,?_⟩
  exact FieldSquare.comparison a e h (cubic_degree T hT h3) (residue T hT)
    d f (uniformizer T hT) (uniformizer_isUniformizer T hT) p hπ
    (laurentPsi k) (laurentPsi_conductor k) hK hF m hm hp y hv ξ J η hJ I χ had
    (model J η hs) ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩ A hi
    (parameter m hp c _ hΓ) hω hM

/-- The explicit Weil representation of the normalized monomial
construction in some coordinates of E over the chosen base parameter.
This predicate contains no matching condition. -/
def Realizes (R : Weil F) : Prop :=
  ∃ (b : LocalIdentification k⸨X⸩ E) (T : k⸨X⸩) (hT : 0 < T.order)
      (c : kˣ) (_ : T.order = 3) (hprod : T * b.e.symm β = criticalB m c),
    (∀ x, b.e (embed T hT x) = algebraMap F E ((coordinates F t ht).e x)) ∧
    let Γ := gamma m hp (b.e.symm β) (product_ne_zero T m c _ hprod) (b.pull ξ)
    ∃ hΓ : sw Γ = m, R = (coordinates F t ht).weil (parameter m hp c Γ hΓ)

theorem realizes_exists :
    ∃ R : Weil F, Realizes F t ht E m hp β ξ R := by
  obtain ⟨e,T,hT,c,h3,hprod,hc,ho,_,_⟩ := laurent_field_coordinates F E d f t ht m hp β hβ
  let b : LocalIdentification k⸨X⸩ E := ⟨e,ho⟩
  obtain ⟨hΓ,_,_⟩ := comparison_in_coordinates F t ht E d f p hπ m hp β hβ ξ I χ ha A hi
    b T hT c h3 hprod hc
  exact ⟨_,b,T,hT,c,h3,hprod,hc,hΓ,rfl⟩

/-- Any choice gives the same twisted standard factors, for every
additive character, together with the required central character and
Swan conductor. -/
theorem coordinate_comparison (R : Weil F) (hR : Realizes F t ht E m hp β ξ R) :
    R.det = pullLine F E ξ ∧ A.cls.Scalar (pullLine F E ξ) ∧
    R.cls.swan = m ∧ A.cls.swan = m ∧
    (∀ ψ : LocalAddCharData F, StandardMatch ψ A.cls R.cls) ∧
    ∀ (ν : ContinuousQuasiChar F) (Φ : LocalWeil.W F) (s : ℂ),
      (R.cls.twist ν).standardL Φ s = 1 ∧ (A.cls.twist ν).standardL s = 1 := by
  obtain ⟨b,T,hT,c,h3,hprod,hc,hΓ,rfl⟩ := hR
  obtain ⟨_,hd,hmatch⟩ := comparison_in_coordinates F t ht E d f p hπ m hp β hβ ξ I χ ha A hi
    b T hT c h3 hprod hc
  have hψ := coordinatePsi_conductor F t ht
  have h := (standardMatch_iff _ hψ _ _).mpr hmatch
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => hp (hz.symm ▸ dvd_zero 3)
  have hs := (A.swan_cls _ hψ).trans (AutomorphicCubic.model_swan F E d f p hπ _ hψ m hm
    β (by simpa using hβ) ξ I χ ha A.rep hi A.superc (ringChar.eq _ 3) hp)
  refine ⟨hd,?_,(hmatch.swan hψ).trans hs,hs,fun ψ => h.change ψ,
    fun ν Φ s => ⟨WeilClass.standardL_twist _ ν Φ s, AutoClass.standardL_eq_one _ s⟩⟩
  rw [← hd]
  exact h.1

theorem coordinate_image (e : AutoClass F ≃ WeilClass F) (he : Correspondence F e)
    (R : Weil F) (hR : Realizes F t ht E m hp β ξ R) :
    ∀ ν : ContinuousQuasiChar F, e (A.cls.twist ν) = R.cls.twist ν := by
  obtain ⟨_,_,_,_,h,_⟩ :=
    coordinate_comparison F t ht E d f p hπ m hp β hβ ξ I χ ha A hi R hR
  intro ν
  rw [he.2, (he.1 _ _ _).mp (h (coordinatePsi F t ht))]

end
end GL3LLC.Fourier
