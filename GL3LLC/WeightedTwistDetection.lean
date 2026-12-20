import GL3LLC.DeligneHenniartLarge
import GL3LLC.Section17LoweringUnitLayer
import GL3LLC.NormalizedAdditiveExistence

/-!
# Detecting the determinant with arbitrarily deep twists

At large conductor the central epsilon factor tests the value of
the determinant on a linearization coefficient. Every element with
sufficiently negative valuation occurs. Thus comparison up to a
fixed scalar already implies both determinant equality and exact
comparison. This also applies to the differential dt in place of dt/t.
-/

open LanglandsFirstMainLemma Filter Topology

namespace GL3LLC.RankThree
open IwahoriDeterminantPhase Section17LoweringUnitLayer
noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

include hψ in
theorem prescribed_coefficient (d : ℕ) (hd : 0 < d)
    (c : Fˣ) (hc : ord F (c:F) = ((-(d:ℤ)) : WithTop ℤ)) :
    ∃ ν : LocalQuasiCharData F, ν.conductor = d+1 ∧ TwistCoefficient F ψ ν (c:F) := by
  have ha : IsAdditiveConductor F ψ.character (-1) := hψ ▸ ψ.isConductor
  let j := d/2+1
  have hj : 0 < j := Nat.succ_pos _
  have hjd : j ≤ d := by unfold j; omega
  let f : unitFiltration F j →* ℂˣ :=
    { toFun := fun u => ψ.character ((c:F) * ((u.val : F) - 1))
      map_one' := by simp
      map_mul' := by
        intro u v
        have ht := mul_mem_lattice F (displacement_mem hj u.property)
          (displacement_mem hj v.property)
        have herr := scaled_next_lattice_trivial ψ.character ha hc
          (lattice_antitone F (show (d:ℤ)+1 ≤ (j:ℤ)+j by unfold j; omega) ht)
        change ψ.character ((c:F) * ((u.val:F) * (v.val:F) - 1)) = _
        rw [show (c:F) * ((u.val:F) * (v.val:F) - 1) =
          ((c:F) * ((u.val:F) - 1) + (c:F) * ((v.val:F) - 1)) +
            (c:F) * (((u.val:F) - 1) * ((v.val:F) - 1)) by ring,
          ContinuousAddChar.map_add_eq_mul, ContinuousAddChar.map_add_eq_mul, herr, mul_one] }
  letI : DivisibleBy (Additive ℂˣ) ℤ := CubicResidueData.complexUnitsDivisible
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive (unitFiltration F j).subtype)
    (fun _ _ h => Subtype.ext h) (MonoidHom.toAdditive f)
  let χ := MonoidHom.toAdditive.symm g
  have he (u : Fˣ) (hu : u ∈ unitFiltration F j) :
      χ u = ψ.character ((c:F) * ((u:F)-1)) :=
    congrArg Additive.toMul (DFunLike.congr_fun hg (Additive.ofMul (⟨u,hu⟩ : unitFiltration F j)))
  have ht (u : Fˣ) (hu : u ∈ unitFiltration F (d+1)) : χ u = 1 := by
    rw [he u (unitFiltration_antitone F (by omega) hu)]
    exact scaled_next_lattice_trivial ψ.character ha hc
      (by simpa using displacement_mem (Nat.succ_pos d) hu)
  have hcont : Continuous χ := by
    apply continuous_of_continuousAt_one χ
    change Tendsto χ (𝓝 1) (𝓝 (χ 1))
    rw [map_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(unitFiltration_isOpen F (d+1)).mem_nhds (one_mem _)] with u hu
    exact (ht u hu).symm
  let θ : ContinuousQuasiChar F := ⟨χ,hcont⟩
  have hcond : IsMultiplicativeConductor F θ (d+1) := by
    refine ⟨ht,?_⟩
    intro r hr
    by_contra h
    apply loweringGradedCharacter_ne_one d hd ψ.character ha (c:F) hc
    apply MonoidHom.ext
    intro a
    obtain ⟨u,rfl⟩ := unitGradedMk_surjective F d a
    rw [loweringGradedCharacter_mk, ← he _ (unitFiltration_antitone F hjd u.property)]
    exact hr u (unitFiltration_antitone F (by omega) u.property)
  refine ⟨⟨θ,d+1,hcond⟩,rfl,Or.inr ⟨hd,hc⟩,he⟩

include hψ in
/-- Equality of weighted twisted factors forces agreement of determinants,
even when the fixed scalar factors have not yet been identified. -/
theorem det_of_weighted_twists (hchar : residueCharacteristic F = 3)
    (a : AutoClass F) (r : WeilClass F) (ω : ContinuousQuasiChar F)
    (hw : a.Scalar ω) (hp : ¬3 ∣ a.swan) (A B : ℂˣ)
    (he : ∀ ν : ContinuousQuasiChar F,
      (A:ℂ) * (r.twist ν).eps ψ (1/2) = (B:ℂ) * (a.twist ν).eps ψ (1/2)) :
    r.det = ω := by
  let D := a.swan + r.swan
  have hlarge (d : ℕ) (hd : D < d) (c : Fˣ)
      (hc : ord F (c:F) = ((-(d:ℤ)) : WithTop ℤ)) :
      A * ω c = B * r.det c := by
    obtain ⟨ν,hν,ht⟩ := prescribed_coefficient ψ hψ d (by omega) c hc
    obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := ν) (ψ := ψ)
    have hW := WeilClass.large_twist_eps hchar ψ r ν (by unfold D at hd; omega) c ht Γ (1/2)
    have hA := a.large_twist_eps ω hw hp hchar ψ hψ ν (by unfold D at hd; omega) c ht Γ (1/2)
    have hne : (r.twist ν.character).eps ψ (1/2) ≠ 0 := by
      obtain ⟨R,hR⟩ := Weil.cls_surjective (r.twist ν.character)
      rw [← hR,Weil.eps_cls, LocalWeil.epsilon_half]
      exact Units.ne_zero _
    rw [hW] at hne
    have h := he ν.character
    rw [hW,hA,← mul_assoc,← mul_assoc] at h
    have h' := mul_right_cancel₀ (right_ne_zero_of_mul hne) h
    apply Units.ext
    rw [Units.val_mul,Units.val_mul]
    exact (div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _)).mp
      (by simpa only [div_eq_mul_inv] using h')
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr x.ne_zero)
  let j := D + n.natAbs + 1
  obtain ⟨y,hy⟩ := exists_ord_eq F (-(j:ℤ))
  let u := Units.mk0 y ((ord_ne_top_iff F).mp (by rw [hy];simp))
  have hu : ord F (u:F) = ((-(j:ℤ)) : WithTop ℤ) := hy
  have h1 := hlarge j (by unfold j; omega) u hu
  have h2 := hlarge ((j:ℤ)-n).toNat (by unfold j; omega) (u*x) (by
    rw [Units.val_mul,ord_mul,hu,← hn]
    exact congrArg (fun z : ℤ => (z : WithTop ℤ))
      (show -(j:ℤ) + n = -(((j:ℤ)-n).toNat:ℤ) by unfold j; omega))
  rw [map_mul,map_mul,← mul_assoc,← mul_assoc,h1] at h2
  exact (mul_left_cancel h2).symm

include hψ in
theorem match_of_weighted_twists (hchar : residueCharacteristic F = 3)
    (a : AutoClass F) (r : WeilClass F) (ω : ContinuousQuasiChar F)
    (hw : a.Scalar ω) (hp : ¬3 ∣ a.swan) (t : Fˣ)
    (he : ∀ (ν : ContinuousQuasiChar F) (s : ℂ),
      (r.det t:ℂ) * (r.twist ν).eps ψ s = (ω t:ℂ) * (a.twist ν).eps ψ s) :
    r.det = ω ∧ Match ψ a r := by
  have h := det_of_weighted_twists ψ hψ hchar a r ω hw hp (r.det t) (ω t)
    (fun ν => he ν (1/2))
  refine ⟨h,h.symm ▸ hw,?_⟩
  intro ν s
  exact mul_left_cancel₀ (ω t).ne_zero (by simpa only [h] using he ν s)

end
end GL3LLC.RankThree
