import GL3LLC.AutomorphicSelfTwistRange
import GL3LLC.AutomorphicShiftCharacter
import GL3LLC.AutomorphicShiftBound

/-!
# Intertwining at the translated simple stratum

The two classical inputs are the full-character (t = 0) cases in
Bushnell–Henniart, Local Langlands correspondence and ramification for
Carayol representations, https://arxiv.org/pdf/1611.09258, §§2.3 and
2.5, preprint pp. 23–25, published pp. 1975, 1977. The underlying
results are BK93 (3.3.2) and (3.5.11).

We construct the intertwining element using the value of an actual
inducing function at a point of its support. The two applications of
the classical theorems use respectively the original parameter and
the translated parameter, with minimality proved for both.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

namespace CompactInducedLine

open CompactLineCriterion

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

def conjugateWeight (H : Subgroup G) (θ : H →* ℂˣ)
    (g : G) (hg : ∀ u, u ∈ H ↔ g⁻¹*u*g ∈ H) : H →* ℂˣ where
  toFun u := θ ⟨g⁻¹*u.val*g,(hg _).mp u.property⟩
  map_one' := by
    convert θ.map_one using 2
    exact Subtype.ext (by simp)
  map_mul' u v := by
    rw [← map_mul]
    exact congrArg θ (Subtype.ext (by simp [mul_assoc]))

theorem IntertwinesPair.conjugate {H : Subgroup G} {θ φ : H →* ℂˣ}
    (hi : ∃ t, IntertwinesPair H θ H φ t) (g : G) (hg : ∀ u, u ∈ H ↔ g⁻¹*u*g ∈ H) :
    ∃ t, IntertwinesPair H (conjugateWeight H θ g hg) H φ t := by
  obtain ⟨t, ht⟩ := hi
  refine ⟨g*t, fun u hu hgu => ?_⟩
  have he : g⁻¹*(g*t*u*(g*t)⁻¹)*g = t*u*t⁻¹ := by group
  have htu := (hg _).mp hgu
  rw [he] at htu
  exact (congrArg θ (Subtype.ext he)).trans (ht u hu htu)

end CompactInducedLine

namespace CubicParameter

open CompactInducedLine CompactLineCriterion GodementJacquet AutomorphicCubic
open IwahoriUnits IwahoriDeterminantPhase Section17IwahoriPowers

variable {F V : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
  {m : ℕ} (A : CubicParameter F m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m) (hs : A.IsAdapted ψ)
  (ρ : Representation ℂ (Group3 F) V) (ξ : ContinuousQuasiChar A.E)
  (hmodel : A.Model ψ ρ ξ) (ν : LocalQuasiCharData F)
  (he : Nonempty (Representation.Equiv ρ (twist F ρ ν.character)))

noncomputable def twistedWeight : A.H →* ℂˣ :=
  A.θ * (ν.character.toMonoidHom.comp (Matrix.GeneralLinearGroup.det.comp A.H.subtype))

namespace ClassicalAdjustment

/-- BH19Car §2.5, Note (2), for the twisting datum (d,c,ν). -/
axiom twist_conjugacy (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (hmin : A.Minimal) (hs : A.IsSimple ψ)
    (ν : LocalQuasiCharData F) (d : ℕ) (hν : ν.conductor = d+1)
    (hpos : 0 < d) (hd : 3*d < m) (c : F)
    (hc : ord F c = ((-(d:ℤ)):WithTop ℤ)) (hlin : TwistCoefficient F ψ ν c)
    (hint : ∃ t, IntertwinesPair A.H A.θ A.H (A.twistedWeight ν) t) :
    ∃ g ∈ U F 1 (by decide), ∃ hg : ∀ u, u ∈ A.H ↔ g⁻¹*u*g ∈ A.H,
      conjugateWeight A.H A.θ g hg = A.twistedWeight ν

/-- BH19Car §2.3, Remarks (2)–(3), for two full characters of
the same simple-character set. -/
axiom same_set (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (hmin : A.Minimal) (hs : A.IsSimple ψ) (φ : A.H →* ℂˣ)
    (hφ : Simple F A.E A.degree A.res A.pi A.uniformizer m ψ A.β φ)
    (hint : ∃ t, IntertwinesPair A.H φ A.H A.θ t) : φ = A.θ

end ClassicalAdjustment

include hψ hchar hp hs hmodel he in
theorem self_twist_intertwines :
    ∃ t, IntertwinesPair A.H A.θ A.H (A.twistedWeight ν) t := by
  obtain ⟨ha,I,χ,ht,hi⟩ := hmodel
  obtain ⟨hle, hr⟩ := restriction_eq_of_agrees F A.E A.degree A.res A.pi A.uniformizer
    m (by omega) ψ hψ hchar A.β A.order A.θ hs ξ ha I χ ht
  have ho : Occurs ρ A.H (A.twistedWeight ν) := by
    obtain ⟨v,hv,hvχ⟩ := CompactInducedLine.occurs I χ ρ hi
    obtain ⟨e⟩ := he
    refine ⟨e.symm v, fun hz => hv (e.symm.toLinearEquiv.map_eq_zero_iff.mp hz), fun u => ?_⟩
    have ht' := Representation.IntertwiningMap.isIntertwining _ _
      e.symm.toIntertwiningMap u.val v
    have hvu : ρ u.val v = (A.θ u : ℂ) • v := by
      rw [← hr]
      exact hvχ (Subgroup.inclusion hle u)
    rw [twist_apply, hvu, map_smul, map_smul] at ht'
    change (ν.character (Matrix.GeneralLinearGroup.det u.val) : ℂ) •
      ((A.θ u : ℂ) • e.symm v) = ρ u.val (e.symm v) at ht'
    rw [smul_comm, ← mul_smul] at ht'
    exact ht'.symm
  obtain ⟨g,hg⟩ := intertwines_of_occurs I χ A.H (A.twistedWeight ν) ρ hi ho
  exact ⟨g, fun u hu hgu =>
    (DFunLike.congr_fun hr ⟨_,hgu⟩).symm.trans (hg u hu (hle hgu))⟩

variable (b : ℕ) (hm : m = 4*b) (d : ℕ) (hν : ν.conductor = d+1)
  (hpos : 0 < d) (hd : 3*d < m) (c : F)
  (hc : ord F c = ((-(d:ℤ)):WithTop ℤ)) (hlin : TwistCoefficient F ψ ν c)

include hψ hchar hp hs hmodel he hm hν hd hc hlin

include hpos in
/-- The first conjugator is used only for its congruence. -/
theorem self_twist_shift :
    ∃ g ∈ U F 1 (by decide), InIwahoriPower F (-2*(b:ℤ))
      (g.val * A.matrix * (g⁻¹).val - (A.matrix + algebraMap F (Mat F) c)) := by
  obtain ⟨g,hg,hn,hw⟩ := ClassicalAdjustment.twist_conjugacy A ψ hψ hchar (by omega)
    hp (A.minimal hp) hs.1 ν d hν hpos hd c hc hlin
    (A.self_twist_intertwines ψ hψ hchar hp hs ρ ξ hmodel ν he)
  refine ⟨g,hg,(A.shift_character_iff b hm ψ hψ hs.1 ν d hν hd c hlin g hg).mp ?_⟩
  intro u _ hgu hu
  exact DFunLike.congr_fun hw ⟨u,hu⟩

/-- Every normalizer satisfying the congruence has the desired values
on all of H¹. We only need its action on H¹, including at the endpoint. -/
theorem self_twist_normalizer (g : Group3 F) (hg : g ∈ U F 1 (by decide))
    (hn : ∀ u, u ∈ A.H ↔ g⁻¹*u*g ∈ A.H)
    (hclose : InIwahoriPower F (-2*(b:ℤ))
      (g.val * A.matrix * (g⁻¹).val - (A.matrix + algebraMap F (Mat F) c))) :
    ∀ (u : Group3 F) (hu : u ∈ A.H) (hgu : g⁻¹*u*g ∈ A.H),
      A.θ ⟨g⁻¹*u*g,hgu⟩ = A.θ ⟨u,hu⟩ * ν.character (Matrix.GeneralLinearGroup.det u) := by
  have ho : ord A.E (A.β + algebraMap F A.E c) = ((-(m:ℤ)):WithTop ℤ) := by
    have hlt : ord A.E A.β < ord A.E (algebraMap F A.E c) := by
      rw [A.beta_order, A.shift_scalar_order c d hc, WithTop.coe_lt_coe]
      omega
    rw [ord_add_eq_min A.E hlt.ne, min_eq_left hlt.le, A.order]
  let D : CubicParameter F m := {A with
    β := A.β + algebraMap F A.E c
    order := ho
    θ := A.twistedWeight ν}
  have hi := A.self_twist_intertwines ψ hψ hchar hp hs ρ ξ hmodel ν he
  have heq := (A.shift_character_iff b hm ψ hψ hs.1 ν d hν hd c hlin g hg).mpr hclose
  have hdeep (u : Group3 F) (hu : u ∈ U F ((m/2+1:ℕ):ℤ) (by omega)) :
      u ∈ U F (2*(b:ℤ)+1) (by omega) := U_antitone F _ _ (by omega) hu
  have hsD : D.IsSimple ψ := by
    intro u hu
    change A.θ ⟨u,_⟩ * ν.character (Matrix.GeneralLinearGroup.det u) =
      ψ.character (A.embed (A.β + algebraMap F A.E c) * (u.val - 1)).trace
    rw [map_add, AlgHom.commutes]
    exact A.shift_character b hm ψ hs.1 ν d hν hd c hlin u (hdeep u hu) _
  have hw := ClassicalAdjustment.same_set D ψ hψ hchar (by omega) hp (D.minimal hp) hsD
    (conjugateWeight A.H A.θ g hn) (by
      intro u hu
      exact (heq u (hdeep u hu) ((hn _).mp (deep_le_simple F A.E A.degree A.res
        A.pi A.uniformizer m hu)) _).trans (hsD u hu))
    (IntertwinesPair.conjugate hi g hn)
  intro u hu _
  exact DFunLike.congr_fun hw ⟨u,hu⟩

end CubicParameter

end GL3LLC
