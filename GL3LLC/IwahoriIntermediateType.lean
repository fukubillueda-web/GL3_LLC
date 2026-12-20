import GL3LLC.IwahoriTypeDimension
import GL3LLC.VectorIntertwining
import GL3LLC.IwahoriRegularTrace
import GL3LLC.MinimalCubicTypes

/-!
# A regular inducing representation of the Iwahori normalizer

For a prime-to-three Swan conductor the adapted cubic type induces to
the normalizer. A function supported on the identity coset retains the
deep simple character, represented here by its regular residue digits.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open AutomorphicCubic GodementJacquet IwahoriUnits VectorInduction ClassicalIntertwining
open Section17Supercuspidal Section17ClassicalDepth CubicResidueData

noncomputable section

private theorem lift_eigenvector {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (J L : Subgroup G) (hJL : J ≤ L) (Λ : Representation ℂ J W)
    (H : Subgroup G) (hHJ : H ≤ J) (hHL : H ≤ L)
    (χ : H →* ℂˣ) (w : W) (hw : w ≠ 0)
    (he : ∀ x : H, Λ ⟨x.val,hHJ x.property⟩ w = (χ x : ℂ) • w) :
    ∃ v : intermediateSpace J L hJL Λ, v ≠ 0 ∧ ∀ x : H,
      intermediate J L hJL Λ ⟨x.val,hHL x.property⟩ v = (χ x : ℂ) • v := by
  let D := J.subgroupOf L
  let σ : Representation ℂ D W :=
    MonoidHom.comp Λ (Subgroup.subgroupOfEquivOfLe hJL).toMonoidHom
  refine ⟨includeOne D σ w, (map_ne_zero_iff _ (includeOne_injective D σ)).mpr hw, ?_⟩
  intro x
  let i : D := ⟨⟨x.val,hHL x.property⟩,hHJ x.property⟩
  have hx : σ i w = (χ x : ℂ) • w := he x
  change rep D σ i.val (includeOne D σ w) = (χ x : ℂ) • includeOne D σ w
  rw [← includeOne_comm, hx, map_smul]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem regular_matrix (π : Fˣ) (hπ : ord F (π:F) = 1) (m : ℕ) (hm : 0 < m)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (A : CubicParameter F m) :
    ∃ a : Coeff F, ∀ x : U F (m:ℤ) (by exact_mod_cast hm),
      gradedChar π hπ (m:ℤ) (by exact_mod_cast hm) (basePsi F ψ hψ) a x =
        ψ.character (A.matrix * (x.val.val - 1)).trace := by
  let b := Units.mk0 A.β ((ord_ne_top_iff A.E).mp (by rw [A.order]; simp))
  have hb : unitOrder A.E b = -(m:ℤ) := WithTop.coe_injective (by
    rw [← ord_coe_eq_unitOrder]
    exact A.order)
  have hs := embUnit_shift F A.E A.degree A.res A.pi A.uniformizer b
  rw [hb] at hs
  obtain ⟨a,ha⟩ := shift_regular π hπ (m:ℤ) (by exact_mod_cast hm) ψ hψ _ hs
  refine ⟨a, fun x => ?_⟩
  rw [ha x, embUnit_val]
  rfl

theorem exists_intermediate (π : Fˣ) (hπ : ord F (π:F) = 1)
    (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
    (hsw : swanConductor F ρ = m) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
        (Λ : Representation ℂ (K F) W),
      IsInduced (K F) Λ ρ ∧
      Module.finrank ℂ W = (residueCard F - 1)^2 * residueCard F ^ (m-1) ∧
      ∃ (a : Coeff F) (v : W), v ≠ 0 ∧ ∀ x : U F (m:ℤ) (by exact_mod_cast hm),
        Λ ⟨x.val,U_le_K F _ _ x.property⟩ v =
          (gradedChar π hπ (m:ℤ) (by exact_mod_cast hm) (basePsi F ψ hψ) a x : ℂ) • v := by
  obtain ⟨A, _, ha, ho, _⟩ :=
    (CubicParameter.minimal_cubic_types F ρ ψ hψ m hρ hchar hsw hp).1
  obtain ⟨Λ,hΛ,_,hind⟩ := simple_type_space F A.E A.degree A.res A.pi A.uniformizer
    m hm hp ψ hψ A.β A.order A.θ ha.1 ((m+1)/2) (by omega) rfl ρ hρ ho
  letI : FiniteDimensional ℂ (weightSpace ρ A.H A.θ) :=
    finite_simple_space F A.E A.degree A.res A.pi A.uniformizer m ψ hψ A.β A.order
      A.θ ha.1 ρ hρ
  have hi := A.typeJ_index_ne_zero hm
  refine ⟨intermediateSpace (A.typeJ hm) (K F) (A.typeJ_le hm) Λ, inferInstance, inferInstance,
    finiteDimensional_intermediate _ _ _ Λ hi, intermediate _ _ (A.typeJ_le hm) Λ,
    transitivity_vector _ _ (A.typeJ_le hm) Λ ρ hind, ?_, ?_⟩
  · rw [finrank_intermediate _ _ _ _ hi]
    exact A.type_dim_product hm hp ψ hψ hchar ha ρ hρ ho
  obtain ⟨a,ha'⟩ := regular_matrix π hπ m hm ψ hψ A
  have hj : U F (m:ℤ) (by exact_mod_cast hm) ≤ A.typeJ hm :=
    (U_antitone F _ _ (by omega)).trans
      (U_le_layer F A.E A.degree A.res A.pi A.uniformizer ((m+1)/2) (by omega))
  obtain ⟨w,hw,he⟩ := ho
  let v : weightSpace ρ A.H A.θ := ⟨w,he⟩
  have hv : v ≠ 0 := fun h => hw (congrArg Subtype.val h)
  refine ⟨a,lift_eigenvector _ _ (A.typeJ_le hm) Λ _ hj (U_le_K F _ _)
    (gradedChar π hπ (m:ℤ) (by exact_mod_cast hm) (basePsi F ψ hψ) a) v hv ?_⟩
  intro x
  have hx : x.val ∈ U F ((m/2+1 : ℕ):ℤ) (by omega) :=
    U_antitone F _ _ (by omega) x.property
  apply Subtype.ext
  rw [hΛ,ha' x]
  change ρ x.val w = (ψ.character (A.matrix * (x.val.val - 1)).trace : ℂ) • w
  rw [CubicParameter.matrix, ← ha.1 x.val hx]
  exact he ⟨x.val, deep_le_simple F A.E A.degree A.res A.pi A.uniformizer m hx⟩

end

end GL3LLC.IwahoriNormalizer
