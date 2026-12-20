import GL3LLC.FourierAutomorphicFamily
import GL3LLC.FourierFiberDeterminant
import GL3LLC.TameCorrespondence

/-!
# Fibers of the normalized cubic deformation

Bundle the initial polar representative, tame part and deformation
exponents. No comparison is part of the data. A parameter, a scalar
character and an adapted type are obtained at every finite point.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open WittPolar LaurentEmbedding LaurentEmbedding.Extension CompactInducedLine
open RankThree GodementJacquet Section17Supercuspidal Section17ClassicalDepth

noncomputable section

structure Deformation (k : Type) [Field k] [Finite k] [CharP k 3] where
  m : ℕ
  n : ℕ
  e : ℕ
  l : ℕ
  c : kˣ
  Γ : ContinuousQuasiChar k⸨X⸩
  a : WittPolar.Vector k n
  ha : Standard a
  hm : m = weight a
  hpos : 3 < m
  hp : ¬ 3 ∣ m
  hn : 0 < n
  he : e ≤ n
  hml : m - 1 = 3^e * l
  hl : 0 < l
  hlp : ¬ 3 ∣ l
  hr : Represents a Γ

namespace Deformation

variable {k K : Type} [Field k] [Finite k] [CharP k 3]
  [Field K] [Finite K] [CharP K 3] (D : Deformation k) (y : k[X] →+* K)

def locus := deformedL D.a D.m D.e D.l

theorem open_nonempty :
    ∃ z : k, (z = 0 ∨ z = 1) ∧ D.locus.eval z ≠ 0 :=
  deformedL_open D.a D.m D.e D.l D.ha D.hm D.hpos D.hp D.hlp

theorem locus_ne : D.locus ≠ 0 := by
  obtain ⟨z,_,hz⟩ := D.open_nonempty
  exact fun h => hz (by rw [h,Polynomial.eval_zero])

def T := deformedT D.a D.m D.e D.l D.c

def B := deformedBeta D.a D.m D.e D.l

theorem T_order : D.T.order = 3 :=
  (deformed_orders D.a D.m D.e D.l D.c D.ha D.hm D.hpos D.hp).1

theorem T_leading : IsUnit (D.T.coeff 3) :=
  (deformed_orders D.a D.m D.e D.l D.c D.ha D.hm D.hpos D.hp).2.1

def t := WittLift.map y D.T

def beta := WittLift.map y D.B

theorem degree : (D.t y).order = 3 := by
  obtain ⟨_, ht, _⟩ :=
    deformed_specialization D.a D.m D.e D.l D.c D.ha D.hm D.hpos D.hp D.he D.hml D.hl y
  exact order_of_cubic_parameter _ ht

theorem positive : 0 < (D.t y).order := by rw [D.degree]; decide

def xi : ContinuousQuasiChar K⸨X⸩ :=
  deformedXi D.a D.m D.e D.l D.ha D.hm D.hpos D.hp y (familyTame D.a D.Γ y)

def line : ContinuousQuasiChar K⸨X⸩ :=
  scalarLine (D.t y) (D.positive y) (D.xi y)

def inducing : ContinuousQuasiChar K⸨X⸩ := familyGamma D.a D.e D.l D.Γ y

theorem sw_inducing : sw (D.inducing y) = D.m :=
  familyGamma_sw D.a D.m D.e D.l D.ha D.hm D.hpos D.hp D.he D.hml D.hl D.Γ D.hr y

def fiber : Weil K⸨X⸩ :=
  parameter D.m D.hp (Units.map (y.comp Polynomial.C).toMonoidHom D.c)
    (D.inducing y) (D.sw_inducing y)

theorem sw_initial : sw D.Γ = D.m := (D.hr.weight_eq D.ha).symm.trans D.hm.symm

def initial : Weil k⸨X⸩ := parameter D.m D.hp D.c D.Γ D.sw_initial

def origin (k : Type) [Field k] : k[X] →+* k := Polynomial.evalRingHom 0

theorem fiber_zero : D.fiber (origin k) = D.initial :=
  (family_parameter_zero D.a D.m D.e D.l D.hp D.c D.Γ D.sw_initial).choose_spec

def adapted (I : Subgroup (Group3 K⸨X⸩)) (χ : I →* ℂˣ) : Prop :=
  CubicAdapted (D.t y) (D.positive y) (D.degree y) D.m (D.beta y) (D.xi y) I χ

theorem exists_adapted :
    sw (D.xi y) ≤ D.m - 1 ∧
    ∃ (I : Subgroup (Group3 K⸨X⸩)) (χ : I →* ℂˣ), D.adapted y I χ ∧
      IsSupercuspidal (rep I χ) ∧ swanConductor K⸨X⸩ (rep I χ) = D.m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hs,ht,_⟩ :=
    deformed_type D.a D.m D.e D.l D.c D.ha D.hm D.hpos D.hp D.he D.hml D.hl y
      (familyTame D.a D.Γ y) (familyTame_trivial D.a D.Γ D.hr y)
  exact ⟨hs,ht⟩

theorem match_on_open (hy : y D.locus ≠ 0) :
    (D.fiber y).det = D.line y ∧
      ∀ (I : Subgroup (Group3 K⸨X⸩)) (χ : I →* ℂˣ), D.adapted y I χ →
        ∃ hs : IsSupercuspidal (rep I χ),
          Match (laurentPsi K) (model I χ hs).cls (D.fiber y).cls := by
  obtain ⟨_,_,_,h⟩ :=
    generic_match D.a D.m D.e D.l D.c D.ha D.hm D.hpos D.hp D.hn D.he D.hml D.hl
      y (familyTame D.a D.Γ y) (familyTame_trivial D.a D.Γ D.hr y) hy
  exact h


end Deformation

open AutomorphicCubic CubicIwahoriBasis Deformation

variable {k : Type} [Field k] [Finite k] [CharP k 3]

theorem model_scalar (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
    (m : ℕ) (β : k⸨X⸩) (ξ : ContinuousQuasiChar k⸨X⸩)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
    (ht : CubicAdapted T hT h3 m β ξ I χ) (hs : IsSupercuspidal (rep I χ)) :
    (model I χ hs).cls.Scalar (scalarLine T hT ξ) := by
  let E := Extension T hT
  let x : ContinuousQuasiChar E := ξ
  let d := cubic_degree T hT h3
  let f := residue T hT
  let p := uniformizer T hT
  let h := uniformizer_isUniformizer T hT
  have hi : IsInduced I χ (rep I χ) := ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩
  intro t v
  have he : Units.map (algebraMap k⸨X⸩ (Mat k⸨X⸩)).toMonoidHom t =
      embUnit k⸨X⸩ E d f p h (Units.map (algebraMap k⸨X⸩ E).toMonoidHom t) := by
    apply Units.ext
    rw [embUnit_val]
    exact (AlgHom.commutes (emb k⸨X⸩ E d f p h) (t : k⸨X⸩)).symm
  rw [he]
  exact central_character k⸨X⸩ E d f p h (laurentPsi k) m (identify T hT β) x I χ ht _ hi t v

/-- Critical normalization preserves not only the compact induction
and the Fourier parameter but also the restricted scalar character. -/
theorem exists_deformation (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
    (m : ℕ) (hpos : 3 < m) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
    (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
    (ht : CubicAdapted T hT h3 m β ξ I χ) :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (D : Deformation k) (hΓ : sw Γ = m),
      D.m = m ∧ D.adapted (origin k) I χ ∧ IsSupercuspidal (rep I χ) ∧
      D.line (origin k) = scalarLine T hT ξ ∧
      D.fiber (origin k) = parameter m hp c Γ hΓ := by
  intro Γ
  obtain ⟨a,ha,hm,e,l,he,hml,hl,hlp,_,hr,_,_,_,⟨hU,h3',ht'⟩,hs,_⟩ :=
    deformation_of_adapted T hT h3 m hpos hp c β hprod ξ I χ ht
  let D : Deformation k := ⟨m,m,e,l,c,Γ,a,ha,hm,hpos,hp,by omega,he,hml,hl,hlp,hr⟩
  have hz : D.adapted (origin k) I χ := by
    unfold adapted xi origin
    rw [familyTame_zero]
    exact ht'
  refine ⟨D,D.sw_initial,rfl,hz,hs,?_,D.fiber_zero⟩
  exact AutoClass.scalar_unique (model_scalar _ _ (D.degree _) _ _ _ I χ hz hs)
    (model_scalar T hT h3 m β ξ I χ ht hs)

end
end GL3LLC.Fourier
