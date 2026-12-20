import GL3LLC.WeilCoordinates
import GL3LLC.RankThreePrime
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Normalized rank-three Weil classes in new local coordinates

An isomorphism of valued local fields transports the determinant normalization
along the chosen element of the multiplicative group. Degree-one restriction
preserves Swan conductors and reflects isomorphisms, giving equal cardinalities
without a finiteness assumption or a counting formula.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalIdentification

open LocalWeil RankThree CategoryTheory

noncomputable section

variable {K F : Type} [Field K] [Field F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (a : LocalIdentification K F)


/-- The inverse isomorphism preserves the normalized valuation. -/
def symm : LocalIdentification F K where
  e := a.e.symm
  order y := by simpa using (a.order (a.e.symm y)).symm

@[simp] theorem symm_units (π : Kˣ) : a.symm.units (a.units π) = π := by
  apply Units.ext
  exact a.e.symm_apply_apply (π : K)

theorem weil_det_units (R : Weil K) (π : Kˣ) :
    (a.weil R).det (a.units π) = R.det π := by
  have h : R.det = a.pull (a.symm.pull R.det) := by
    apply ContinuousMonoidHom.ext
    intro u
    rw [pull_apply, pull_apply, a.symm_units]
  rw [a.det R _ h, pull_apply, a.symm_units]

/-- The epsilon exponent recovers the Artin conductor in either coordinate system. -/
theorem weil_artin (R : Weil K) :
    artinConductor F (a.weil R).rep = artinConductor K R.rep := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  obtain ⟨ψ, hψ⟩ := CubicResidueData.exists_conductor_neg_one K
  have hφ : (a.psi ψ).conductor = -1 :=
    Fourier.tame_trace_conductor K F (by rw [a.degree]; exact fun hd =>
      (residueCharacteristic_prime K).ne_one (Nat.eq_one_of_dvd_one hd)) ψ hψ
  suffices h : (artinConductor F (a.weil R).rep : ℤ) +
        (Module.finrank ℂ (a.weil R).rep : ℤ) * (a.psi ψ).conductor =
        (artinConductor K R.rep : ℤ) + (Module.finrank ℂ R.rep : ℤ) * ψ.conductor by
    rw [hφ, hψ, R.dim, (a.weil R).dim] at h
    omega
  refine EpsilonPower.exponent_recovery K (b := (central K R.rep ψ : ℂ))
    (central F (a.weil R).rep (a.psi ψ)).ne_zero ?_
  intro s
  rw [← a.power]
  exact epsilon_restrict_one K F a.degree ψ R.rep R.sm s

theorem weil_swan (R : Weil K) :
    (a.weil R).cls.swan = R.cls.swan := by
  obtain ⟨ψ, _⟩ := CubicResidueData.exists_conductor_neg_one K
  rw [Weil.swan_cls _ (a.psi ψ), Weil.swan_cls _ ψ,
      swan_of_irreducible F _ (a.weil R).irr (by rw [(a.weil R).dim]; decide),
      swan_of_irreducible K _ R.irr (by rw [R.dim]; decide),
      a.weil_artin R, (a.weil R).dim, R.dim]

theorem weil_cls_inj {R S : Weil K} (h : (a.weil R).cls = (a.weil S).cls) : R.cls = S.cls := by
  letI := a.algebra
  letI := a.extendsValuation
  letI := a.finite
  letI := a.separable
  obtain ⟨i⟩ := (Weil.cls_eq_iff _ _).mp h
  apply (Weil.cls_eq_iff _ _).mpr
  refine ⟨Action.mkIso ((Action.forget (FGModuleCat ℂ) (W F)).mapIso i) ?_⟩
  intro g
  obtain ⟨t, rfl⟩ := inclusion_surjective_one K F a.degree g
  exact i.hom.comm t

/-- Restriction in degree one preserves the normalized conditions and detects isomorphism. -/
def normalizedWeilEmbedding (π : Kˣ) (m : ℕ) :
    NormalizedWeil π m ↪ NormalizedWeil (a.units π) m where
  toFun r := ⟨(a.weil r.val.out).cls, by
      rw [a.weil_swan, show r.val.out.cls = r.val from Quotient.out_eq _]
      exact r.property.1, by
      rw [Weil.det_cls, a.weil_det_units, ← Weil.det_cls,
        show r.val.out.cls = r.val from Quotient.out_eq _]
      exact r.property.2⟩
  inj' := by
    intro r s e
    have he : (a.weil r.val.out).cls = (a.weil s.val.out).cls := congrArg Subtype.val e
    have h := a.weil_cls_inj he
    apply Subtype.ext
    exact (show r.val.out.cls = r.val from Quotient.out_eq _).symm.trans
      (h.trans (Quotient.out_eq _))

/-- Applying degree-one restriction in both directions avoids choosing mutually inverse
maps of Weil groups. -/
theorem normalizedWeil_equiv (π : Kˣ) (m : ℕ) :
    Nonempty (NormalizedWeil π m ≃ NormalizedWeil (a.units π) m) := by
  have b := a.symm.normalizedWeilEmbedding (a.units π) m
  rw [a.symm_units] at b
  exact Function.Embedding.antisymm (a.normalizedWeilEmbedding π m) b

theorem normalizedWeil_card (π : Kˣ) (m : ℕ) :
    Nat.card (NormalizedWeil π m) = Nat.card (NormalizedWeil (a.units π) m) := by
  obtain ⟨e⟩ := a.normalizedWeil_equiv π m
  exact Nat.card_congr e

end

end GL3LLC.LocalIdentification
