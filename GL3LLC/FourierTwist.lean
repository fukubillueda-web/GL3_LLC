import GL3LLC.WildRankOne
import GL3LLC.FourierParameter

/-!
# Swan conductors of rank-three Fourier twists

We pass to a tame extension of two-power degree on which the representation
is induced from a cyclic cubic. Above the cubic break the norm gives the exact
character depth, while at or below the break the pullback is shallower than
the inducing character. The two depths cannot coincide because the original
Swan conductor is prime to three.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.LocalWeil

open MonomialInduction ArtinTraceCharacter IwahoriDeterminantPhase CubicResidueData CategoryTheory

noncomputable section

section Tame

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]

/-- A rank-one Swan conductor scales by the ramification index, including
the unramified and tame cases. -/
theorem tame_pullback_swan (hchar : residueCharacteristic F = 3)
    (ht : ¬ 3 ∣ Module.finrank F T) (ν : LocalQuasiCharData F) :
    (canonicalLocalQuasiCharData T ν.character.compNorm).conductor - 1 =
      ramificationIndex F T * (ν.conductor - 1) := by
  let μ := canonicalLocalQuasiCharData T ν.character.compNorm
  by_cases hd : 0 < ν.conductor - 1
  · obtain ⟨ψ, hψ⟩ := exists_conductor_neg_one F
    obtain ⟨x, hx⟩ := exists_twistCoefficient F hchar ψ hψ ν
    have ho := (hx.1.resolve_left (fun h => hd.ne' h.1)).2
    let t := Units.mk0 x ((ord_ne_top_iff F).mp (by rw [ho]; simp))
    have hc := (TameHighNorm.high_norm F T _ rfl ψ
      (TameHighCoefficient.trace_conductor F T hchar ht ψ hψ)
      ν _ (by omega) hd t hx).1
    rw [μ.isConductor.unique hc, Nat.add_sub_cancel]
  have htriv : QuasiCharTrivialOnUnitFiltration T μ.character 1 := by
    intro u hu
    apply (ν.trivialOnUnitFiltration_iff 1).mpr (by omega) (normUnits F T u)
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice] at hu ⊢
    obtain ⟨h₁, h₂⟩ := TameHighNorm.norm_bounds F T _ rfl 0 ((u : T) - 1) (by simpa using hu)
    rw [coe_normUnits, norm_apply]
    simpa [sub_add_cancel] using add_mem_lattice F h₂ h₁
  have hμ := μ.isConductor.minimal _ htriv
  change μ.conductor - 1 = _
  rw [show ν.conductor - 1 = 0 by omega, Nat.mul_zero]
  omega

end Tame

section Cubic

variable (T M : Type) [Field T] [Field M]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra T M] [ValuativeExtension T M] [Module.Finite T M] [PrimeCyclicExtension T M]
  (hdeg : Module.finrank T M = 3) (hres : residueDegree T M = 1)
  (b : ℕ) (hbr : PrimeCyclicExtension.IsLowerBreak T M b)

include hdeg hres hbr in
/-- On the cubic inducing field the pulled-back character is either below
the inducing depth, or has exact depth given by the upper norm filtration.
The nondivisibility rules out cancellation at equal depth. -/
theorem cyclic_product_conductor (ξ : LocalQuasiCharData M)
    (hgt : b < ξ.conductor - 1) (hp : ¬ 3 ∣ ξ.conductor - 1 + 2*b)
    (μ : LocalQuasiCharData T) :
    (canonicalLocalQuasiCharData M (ξ.character * μ.character.compNorm)).conductor - 1 + 2*b =
      max (ξ.conductor - 1 + 2*b) (3*(μ.conductor - 1)) := by
  let θ := canonicalLocalQuasiCharData M (ξ.character * μ.character.compNorm)
  let κ := canonicalLocalQuasiCharData M μ.character.compNorm
  obtain ⟨π, hπ, hgen⟩ :=
    exists_uniformizer_and_algebra_adjoin_eq_top_of_residueDegree_eq_one T M hres
  by_cases hd : b < μ.conductor - 1
  · have hn := normMapsUnitFiltration_aboveBreakCanonical_succ T M hbr hd hres π hπ hgen
    rw [hdeg, aboveBreakSourceDepth_eq b 3 hd.le,
      show b + 3*(μ.conductor - 1 - b) = 3*(μ.conductor - 1) - 2*b by omega] at hn
    have hc : IsMultiplicativeConductor M μ.character.compNorm
        (3*(μ.conductor - 1) - 2*b + 1) := by
      apply IsMultiplicativeConductor.of_succ_boundary
      · intro u hu
        exact μ.isConductor.trivial _ (unitFiltration_antitone T (by omega) (hn u hu))
      · intro hvan
        obtain ⟨u, hu, hne⟩ := μ.isConductor.exists_ne_one_of_lt
          (show μ.conductor - 1 < μ.conductor by omega)
        obtain ⟨v, hv, rfl⟩ := (CyclicLoweringLayer.norm_layer T M hdeg hres b hbr _ hd u).mp hu
        exact hne (hvan v hv)
    rcases lt_or_gt_of_ne (show ξ.conductor - 1 + 2*b ≠ 3*(μ.conductor - 1) from
        fun he => hp ⟨_, he⟩) with h | h
    · rw [θ.isConductor.unique (ξ.isConductor.mul_of_lt hc (by omega))]
      omega
    · rw [θ.isConductor.unique (ξ.isConductor.mul_of_gt hc (by omega))]
      omega
  have hn := normMapsUnitFiltration_break_succ T M hbr hres π hπ hgen
  have hk : κ.conductor ≤ b + 1 := by
    apply κ.isConductor.minimal
    intro u hu
    exact μ.isConductor.trivial _ (unitFiltration_antitone T (by omega) (hn u hu))
  rw [θ.isConductor.unique (ξ.isConductor.mul_of_gt κ.isConductor (by omega))]
  omega

end Cubic

set_option maxHeartbeats 1200000 in
/-- The twist formula for a prime-to-three rank-three Swan conductor,
computed after tame restriction to a cyclic induction. -/
theorem prime_twist_swan (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hchar : residueCharacteristic F = 3)
    (V : FDRep ℂ (W F)) (hs : smooth F V) (hi : Irreducible F V)
    (hd : Module.finrank ℂ V = 3) (hp : ¬ 3 ∣ swan F V) (ν : ContinuousQuasiChar F) :
    swan F (twist V (lift F ν)) =
      max (swan F V) (3 * ((canonicalLocalQuasiCharData F ν).conductor - 1)) := by
  letI : CharP (ResidueField F) 3 := by
    have h : ringChar (ResidueField F) = 3 := hchar
    exact h ▸ inferInstanceAs (CharP (ResidueField F) (ringChar (ResidueField F)))
  obtain ⟨ψ, hψ⟩ := exists_conductor_neg_one F
  have hw := irreducible_wild F V ψ hs hi
    (by rw [hd]; exact Nat.prime_three.coprime_iff_not_dvd.mpr hp) 1 (by rw [pow_one, hd, hchar])
  obtain ⟨T, _, _, _, _, _, _, _, _, M, _, _, _, _, _, _, _, _, ξ,
    ⟨k, hk⟩, hdeg, hres, ⟨i⟩, hwT, b, hb, hbr, hgt, hrel⟩ :=
    wild_cyclic_conductor F V hs hw hd ψ hψ
  have ht : ¬ 3 ∣ Module.finrank F T := by
    rw [hk]
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hp' : ¬ 3 ∣ ξ.conductor - 1 + 2*b := by
    rw [← hrel, Nat.prime_three.dvd_mul]
    rintro (h | h)
    · apply ht
      rw [finrank_eq_ramificationIndex_mul_residueDegree]
      exact dvd_mul_of_dvd_left h _
    exact hp h
  have hcard : Nat.card (M ≃ₐ[T] M) = 3 := (IsGalois.card_aut_eq_finrank T M).trans hdeg
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : PrimeCyclicExtension T M :=
    ⟨inferInstance, isCyclic_of_prime_card hcard, hdeg.symm ▸ Nat.prime_three⟩
  let μ : ContinuousQuasiChar T := ν.compNorm
  let τ := induced T M ξ.character
  have hμ : (canonicalLocalQuasiCharData T μ).conductor - 1 =
      ramificationIndex F T * ((canonicalLocalQuasiCharData F ν).conductor - 1) :=
    tame_pullback_swan F T hchar ht (canonicalLocalQuasiCharData F ν)
  have hc := cyclic_product_conductor T M hdeg hres b hbr ξ hgt hp'
    (canonicalLocalQuasiCharData T μ)
  rw [hμ, ← hrel, mul_left_comm 3, Nat.mul_max_mul_left] at hc
  have hr : 1 < Module.finrank ℂ V := by rw [hd]; decide
  obtain ⟨j⟩ := restrict_twist_iso F T V τ i ν
  have hτ := swan_tame_restriction F T hchar ht ψ hψ V hs hw hr τ hwT i
  have hτ' := swan_tame_restriction F T hchar ht ψ hψ _ (smooth_twist F V ν hs)
    (irreducible_wild_twist F V hw _) hr _ (irreducible_wild_twist T τ hwT (lift T μ)) j
  have hir : Irreducible T τ := ⟨fun L hL => hwT.1 _ fun g _ => hL g.val, hwT.2⟩
  have hdim : Module.finrank ℂ τ = 3 := (induced_finrank T M ξ.character).trans hdeg
  have hir' := CubicWeil.irreducible_twist T τ (lift T μ) hir
  have hA := artin_induced_of_residueDegree_one T M hres (traceAddCharData F T ψ) ξ
  have hA' := twist_artin_induced T M hres (traceAddCharData F T ψ) ξ.character μ
  apply Nat.mul_left_cancel (ramificationIndex_pos F T)
  rw [← hτ', ← hc, swan_of_irreducible T _ hir' (by rw [finrank_twist, hdim]; decide),
    finrank_twist, hdim]
  rw [swan_of_irreducible T _ hir (by rw [hdim]; decide), hdim] at hτ
  change artinConductor T (twist (induced T M ξ.character) (lift T μ)) - 3 =
    (canonicalLocalQuasiCharData M (ξ.character * μ.compNorm)).conductor - 1 + 2*b
  dsimp only [τ] at hτ
  have hle : ramificationIndex F T * swan F V ≤
      (canonicalLocalQuasiCharData M (ξ.character * μ.compNorm)).conductor - 1 + 2*b :=
    hc.symm ▸ Nat.mul_le_mul_left _ (le_max_left _ _)
  omega

end

end GL3LLC.LocalWeil

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction WittPolar

/-- Swan conductor of an arbitrary rank-one twist of the Fourier parameter. -/
theorem sigma_twist_swan {k : Type} [Field k] [Finite k] [CharP k 3]
    (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = m)
    (ν : ContinuousQuasiChar k⸨X⸩) :
    swan k⸨X⸩ (twist (sigma m hp c Γ hΓ) (lift k⸨X⸩ ν)) = max m (3 * sw ν) := by
  obtain ⟨hs, hi, hd, hw, _⟩ := basic_properties m hp c Γ hΓ
  rw [prime_twist_swan _ (ringChar.eq _ 3) _ hs hi hd (by rwa [hw]), hw]
  rfl

end GL3LLC.Fourier
