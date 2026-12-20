import GL3LLC.WeilLevel
import GL3LLC.TameInducingConductor
import GL3LLC.TameUnitTransport
import GL3LLC.FourierDegreeOne

/-!
# Tame induction on inertial classes

We use the classification of essentially tame Weil representations
in Bushnell–Henniart I, Appendix A.3, in rank prime to the residue
characteristic. We deduce total ramification, the exact conductor,
and the orbit criterion for characters restricted to units.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open CategoryTheory LocalWeil TameUnitTransport

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- Surjectivity of (A.3.1) in rank prime to the residue characteristic.
Only the existence of an inducing character is used. -/
axiom bh_surjective (V : FDRep ℂ (W F)) (hs : smooth F V)
    (hi : LocalWeil.Irreducible F V) (hp : ¬ residueCharacteristic F ∣ Module.finrank ℂ V) :
    ∃ (E : Type) (_ : Field E) (_ : ValuativeRel E) (_ : TopologicalSpace E)
      (_ : IsNonarchimedeanLocalField E) (_ : Algebra F E) (_ : ValuativeExtension F E)
      (_ : Module.Finite F E) (_ : Algebra.IsSeparable F E) (χ : ContinuousQuasiChar E),
      Module.finrank F E = Module.finrank ℂ V ∧ Nonempty (V ≅ induced F E χ)

variable (E D : Type)
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
    [Field D] [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
    [Algebra F D] [ValuativeExtension F D] [Module.Finite F D] [Algebra.IsSeparable F D]

/-- The bijection (A.3.1) identifies admissible pairs exactly up to
F-isomorphism. The norm tests are those of Fourier.Admissible. -/
axiom bh_iso (he : ¬ residueCharacteristic F ∣ Module.finrank F E)
    (hd : ¬ residueCharacteristic F ∣ Module.finrank F D)
    (hn : Module.finrank F E = Module.finrank F D)
    (χ : ContinuousQuasiChar E) (η : ContinuousQuasiChar D)
    (ha : Admissible F E χ) (hb : Admissible F D η) :
    Nonempty (induced F E χ ≅ induced F D η) ↔
    ∃ e : E ≃ₐ[F] D, (identification e).pull η = χ

theorem swan_equiv (V R : FDRep ℂ (W F)) (hs : smooth F V) (hr : smooth F R)
    (i : V ≅ R) : swan F V = swan F R := by
  obtain ⟨ψ,_⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨f,_⟩ := inertia_iso F V R i
  rw [swan,swan,artinConductor_iso F ψ V R hs hr i,(FDRep.isoToLinearEquiv i).finrank_eq,
    f.finrank_eq]

theorem inducing_line (n m : ℕ) (hp : ¬ residueCharacteristic F ∣ n) (hm : 0 < m)
    (hc : n.Coprime m) (V : WeilLevel F n m) :
    ∃ (E : Type) (_ : Field E) (_ : ValuativeRel E) (_ : TopologicalSpace E)
      (_ : IsNonarchimedeanLocalField E) (_ : Algebra F E) (_ : ValuativeExtension F E)
      (_ : Module.Finite F E) (_ : Algebra.IsSeparable F E) (χ : ContinuousQuasiChar E),
      Module.finrank F E = n ∧ residueDegree F E = 1 ∧
      IsMultiplicativeConductor E χ (m+1) ∧ Nonempty (V.rep ≅ induced F E χ) := by
  obtain ⟨E,_,_,_,_,_,_,_,_,χ,he,⟨i⟩⟩ :=
    bh_surjective F V.rep V.sm V.irr (by rwa [V.dim])
  have he' := he.trans V.dim
  have hsw := (swan_equiv F _ _ V.sm (smooth_induced F E χ) i).symm.trans V.sw
  have hi := irreducible_iso F _ _ i V.irr
  obtain ⟨hr,hχ⟩ := tame_inducing_conductor F E (by rwa [he']) χ hi m hm hsw (by rwa [he'])
  exact ⟨E,_,_,_,_,_,_,_,_,χ,he',hr,hχ,⟨i⟩⟩

variable (he : ¬ residueCharacteristic F ∣ Module.finrank F E)
    (hn : Module.finrank F E = Module.finrank F D)
    (re : residueDegree F E = 1) (rd : residueDegree F D = 1)
    (m : ℕ) (hm : 0 < m) (hc : (Module.finrank F E).Coprime m)
    (χ : ContinuousQuasiChar E) (η : ContinuousQuasiChar D)
    (hχ : IsMultiplicativeConductor E χ (m+1))
    (hη : IsMultiplicativeConductor D η (m+1))

include he hn re rd hm hc hχ hη

theorem induced_iso :
    Nonempty (induced F E χ ≅ induced F D η) ↔ ∃ e : E ≃ₐ[F] D, (identification e).pull η = χ :=
  bh_iso F E D he (by rwa [← hn]) hn χ η
    (admissible_of_coprime F E re he χ m hm
      ((canonicalLocalQuasiCharData E χ).isConductor.unique hχ) hc)
    (admissible_of_coprime F D rd (by rwa [← hn]) η m hm
      ((canonicalLocalQuasiCharData D η).isConductor.unique hη) (by rwa [← hn]))

theorem induced_inertia_iff :
    InertiaIso F (induced F E χ) (induced F D η) ↔
    ∃ e : E ≃ₐ[F] D, pull e m (ExactUnitCharacters.restrict D m η hη) =
      ExactUnitCharacters.restrict E m χ hχ := by
  obtain ⟨_,_,_,hi,_⟩ := tame_induction F E re he χ m hm
    ((canonicalLocalQuasiCharData E χ).isConductor.unique hχ) hc
  rw [InertiaIso.iff_twist F _ _ hi]
  constructor
  · rintro ⟨ν,hν,⟨i⟩⟩
    obtain ⟨j⟩ := twist_induced F E χ ν
    have hu (r : ℕ) (u : Eˣ) (hu : u ∈ unitFiltration E r) :
        (χ * ν.compNorm : ContinuousQuasiChar E) u = χ u := by
      have h0 : u ∈ unitGroup E := unitFiltration_antitone E (Nat.zero_le r) hu
      have hn' : normUnits F E u ∈ unitGroup F := by
        rw [mem_unitGroup_iff_ord_eq_zero, coe_normUnits, ord_norm, re, one_nsmul]
        exact (mem_unitGroup_iff_ord_eq_zero E u).mp h0
      change χ u * ν (normUnits F E u) = χ u
      rw [hν _ hn',mul_one]
    have hv : IsMultiplicativeConductor E (χ * ν.compNorm) (m+1) :=
      ⟨fun u h => (hu _ u h).trans (hχ.trivial _ h),
        fun r h => hχ.minimal r fun u t => (hu r u t).symm.trans (h _ t)⟩
    obtain ⟨e,heq⟩ := (induced_iso F E D he hn re rd m hm hc _ η hv hη).mp ⟨j.symm ≪≫ i⟩
    refine ⟨e,?_⟩
    rw [pull_restrict]
    exact ((ExactUnitCharacters.restrict_eq_iff_norm_twist F m E re χ _ hχ _).mpr
      ⟨ν,hν,heq⟩).symm
  rintro ⟨e,heq⟩
  rw [pull_restrict] at heq
  obtain ⟨ν,hν,hν'⟩ := (ExactUnitCharacters.restrict_eq_iff_norm_twist F m E re χ _
    hχ (pull_conductor e _ η hη)).mp heq.symm
  have hv : IsMultiplicativeConductor E (χ * ν.compNorm) (m+1) :=
    hν' ▸ pull_conductor e _ η hη
  obtain ⟨i⟩ := (induced_iso F E D he hn re rd m hm hc _ η hv hη).mpr ⟨e,hν'⟩
  obtain ⟨j⟩ := twist_induced F E χ ν
  exact ⟨ν,hν,⟨j ≪≫ i⟩⟩

end
end GL3LLC.Fourier
