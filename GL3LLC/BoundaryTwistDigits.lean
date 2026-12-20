import GL3LLC.AutomorphicRootBound

/-!
# Leading digits of the nine self-twists

Products of characters add their ordinary linearizers. The leading digit
therefore identifies a subgroup of order nine with the entire additive
root module. Equality on the last unit layer makes this identification
independent of all the choices of linearizers.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryTwistDigits

open AutomorphicRootBound CubicTwistResidue BoundaryTameDescent BoundaryResidueRootPlane

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  (b : ℕ) (hb : 0 < b) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
  (X : Subgroup (ContinuousQuasiChar F)) (S B : ResidueField F)

local notation "V" => boundaryRootModule S B

include hb hψ hϖ

/-- Any integral scaled linearizer gives the digit of its character. -/
theorem digit_eq (e : X ≃* Multiplicative V)
    (he : ∀ η : X, ∃ (c : F) (r : ringOfIntegers F),
      (r : F) = c * (ϖ : F)^b ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η.val u = ψ.character (c * ((u:F)-1))) ∧
      residueMap F r = (e η).toAdd.val)
    (η : X) (c : F) (r : ringOfIntegers F) (hr : (r : F) = c * (ϖ : F)^b)
    (hl : ∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η.val u = ψ.character (c * ((u:F)-1))) :
    residueMap F r = (e η).toAdd.val := by
  obtain ⟨c',r',hr',hl',he'⟩ := he η
  rw [← he']
  exact (digit_eq_iff F b hb ψ hψ ϖ hϖ _ _ _ _ _ _ hr hr' hl hl').mpr (fun _ _ => rfl)

/-- The leading digit is a group isomorphism to the additive root module.
The group order alone forces the degree-nine polynomial to have enough roots. -/
theorem exists_digit_equiv
    (hX : ∀ η ∈ X, η ≠ 1 → IsMultiplicativeConductor F η (b+1) ∧
      ∃ c : F, ∃ hc : ord F c = ((-(b : ℤ)) : WithTop ℤ),
        (∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η u = ψ.character (c * ((u : F)-1))) ∧
        let γ := residueMap F (leadingUnit F ϖ hϖ b c hc)
        γ ^ 9 + S ^ 3 * γ ^ 3 + B ^ 2 * γ = 0)
    (hcard : Nat.card X = 9) :
    ∃ e : X ≃* Multiplicative V, ∀ η : X, ∃ (c : F) (r : ringOfIntegers F),
      (r : F) = c * (ϖ : F)^b ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η.val u = ψ.character (c * ((u:F)-1))) ∧
      residueMap F r = (e η).toAdd.val := by
  classical
  have hall (η : X) : ∃ (c : F) (r : ringOfIntegers F),
      (r : F) = c * (ϖ : F)^b ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η.val u = ψ.character (c * ((u:F)-1))) ∧
      residueMap F r ∈ V := by
    by_cases h : η.val = 1
    · refine ⟨0, 0, by simp, ?_, by simp⟩
      intro u _
      simp [h]
    obtain ⟨_, c, hc, hl, hroot⟩ := hX _ η.property h
    exact ⟨c, leadingUnit F ϖ hϖ b c hc, rfl, hl, hroot⟩
  choose c r hr hl hroot using hall
  let f : X → Multiplicative V := fun η => Multiplicative.ofAdd ⟨residueMap F (r η), hroot η⟩
  have hinj : Function.Injective f := by
    intro η η' he
    exact (eq_iff_digit_eq F b hb ψ hψ ϖ hϖ X (fun a ha hn => (hX a ha hn).1)
      η η' _ _ _ _ (hr η) (hr η') (hl η) (hl η')).mpr
        (congrArg (fun t : Multiplicative V => t.toAdd.val) he)
  have hbij : Function.Bijective f := by
    apply hinj.bijective_of_nat_card_le
    rw [hcard, Nat.card_congr (Multiplicative.toAdd.trans (boundaryRootModuleEquivRootSet S B)),
      Nat.card_coe_set_eq]
    exact ((boundaryAdditivePolynomial S B).ncard_rootSet_le _).trans_eq
      (boundaryAdditivePolynomial_natDegree S B)
  have hmul (η η' : X) : f (η * η') = f η * f η' := by
    have hradd : ((r η + r η' : ringOfIntegers F) : F) = (c η + c η') * (ϖ:F)^b := by
      rw [Subring.coe_add, hr, hr, add_mul]
    have hladd (u : Fˣ) (hu : u ∈ unitFiltration F (b/2+1)) :
        (η * η').val u = ψ.character ((c η + c η') * ((u:F)-1)) := by
      change η.val u * η'.val u = _
      rw [hl η u hu, hl η' u hu, add_mul, ContinuousAddChar.map_add_eq_mul]
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change residueMap F (r (η*η')) = residueMap F (r η) + residueMap F (r η')
    rw [← map_add]
    exact (digit_eq_iff F b hb ψ hψ ϖ hϖ _ _ _ _ _ _ (hr _) hradd (hl _) hladd).mpr
      (fun _ _ => rfl)
  exact ⟨MulEquiv.mk' (Equiv.ofBijective f hbij) hmul, fun η => ⟨_, _, hr η, hl η, rfl⟩⟩

end GL3LLC.BoundaryTwistDigits
