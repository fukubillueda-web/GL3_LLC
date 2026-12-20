import GL3LLC.LocalIdentification
import GL3LLC.ExactUnitCharacters

/-!
# Transport of unit characters of fixed conductor

An isomorphism of finite local extensions preserves the order, by
comparing base norms in both directions. Its induced pullback of
unit characters respects restriction and all changes of coordinates.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.TameUnitTransport

noncomputable section

variable {F E D H : Type} [Field F] [Field E] [Field D]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Algebra F D] [ValuativeExtension F D] [Module.Finite F D]

variable (e : E ≃ₐ[F] D)

private theorem scaled_order (x : E) :
    residueDegree F D • ord D (e x) = residueDegree F E • ord E x := by
  rw [← ord_norm, ← ord_norm, norm_apply, norm_apply, Algebra.norm_eq_of_algEquiv]

include e in
private theorem residue_dvd : residueDegree F D ∣ residueDegree F E := by
  obtain ⟨x, hx⟩ := exists_ord_eq E 1
  have hne := (ord_ne_top_iff E).mp (by rw [hx]; exact WithTop.coe_ne_top)
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff D).mpr ((map_ne_zero_iff _ e.injective).mpr hne))
  have h := scaled_order e x
  rw [← hd, hx, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_eq_coe,
    nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  exact Int.ofNat_dvd.mp ⟨d, h.symm⟩

include e in
theorem residue_eq : residueDegree F D = residueDegree F E :=
  Nat.dvd_antisymm (residue_dvd e) (residue_dvd e.symm)

@[simp] theorem order (x : E) : ord D (e x) = ord E x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr hx)
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff D).mpr ((map_ne_zero_iff _ e.injective).mpr hx))
  have h := scaled_order e x
  rw [residue_eq e, ← hs, ← hr, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_right_inj (residueDegree_pos F E).ne'] at h
  rw [← hs, ← hr, h]

/-- A finite extension isomorphism with its induced local identification. -/
def identification : LocalIdentification E D := ⟨e.toRingEquiv, order e⟩

@[simp] theorem identification_apply (x : E) : (identification e).e x = e x := rfl

private theorem units_mem (u : unitGroup E) :
    (identification e).units u.val ∈ unitGroup D := by
  rw [← unitFiltration_zero D, LocalIdentification.filtration, unitFiltration_zero]
  exact u.property

/-- Restrict the map of multiplicative groups to the valuation-zero units. -/
def units : unitGroup E ≃* unitGroup D where
  toFun u := ⟨(identification e).units u.val, units_mem e u⟩
  invFun u := ⟨(identification e.symm).units u.val, units_mem e.symm u⟩
  left_inv u := Subtype.ext (Units.ext (e.symm_apply_apply (u.val : E)))
  right_inv u := Subtype.ext (Units.ext (e.apply_symm_apply (u.val : D)))
  map_mul' u v := Subtype.ext ((identification e).units.map_mul u.val v.val)

@[simp] theorem units_val (u : unitGroup E) :
    (units e u).val = Units.map e.toRingEquiv.toMonoidHom u.val := rfl

theorem units_filtration (u : unitGroup E) (r : ℕ) :
    (units e u).val ∈ unitFiltration D r ↔ u.val ∈ unitFiltration E r :=
  (identification e).filtration _ _

/-- Pull back an exact unit character. Surjectivity on every layer
preserves nontriviality on the last layer. -/
def pull (m : ℕ) (χ : ExactUnitCharacters D m) : ExactUnitCharacters E m :=
  ⟨χ.val.comp (units e).toMonoidHom,
    fun u hu => χ.property.1 (units e u) ((units_filtration e u _).mpr hu), by
      intro ht
      apply χ.property.2
      intro v hv
      obtain ⟨u, rfl⟩ := (units e).surjective v
      exact ht u ((units_filtration e u _).mp hv)⟩

@[simp] theorem pull_apply (m : ℕ) (χ : ExactUnitCharacters D m) (u : unitGroup E) :
    (pull e m χ).val u = χ.val (units e u) := rfl

theorem pull_conductor (n : ℕ) (χ : ContinuousQuasiChar D)
    (hχ : IsMultiplicativeConductor D χ n) :
    IsMultiplicativeConductor E ((identification e).pull χ) n :=
  ((identification e).pullData ⟨χ, n, hχ⟩).isConductor

/-- Restriction to units commutes with pullback of continuous characters. -/
theorem pull_restrict (m : ℕ) (χ : ContinuousQuasiChar D)
    (hχ : IsMultiplicativeConductor D χ (m+1)) :
    pull e m (ExactUnitCharacters.restrict D m χ hχ) =
      ExactUnitCharacters.restrict E m ((identification e).pull χ)
        (pull_conductor e (m+1) χ hχ) := rfl

variable (F E) in
@[simp] theorem pull_refl (m : ℕ) (χ : ExactUnitCharacters E m) :
    pull (AlgEquiv.refl (R := F) (A₁ := E)) m χ = χ :=
  Subtype.ext (MonoidHom.ext fun _ => rfl)

theorem pull_trans [Field H] [ValuativeRel H] [TopologicalSpace H]
    [IsNonarchimedeanLocalField H] [Algebra F H] [ValuativeExtension F H] [Module.Finite F H]
    (e' : D ≃ₐ[F] H) (m : ℕ) (χ : ExactUnitCharacters H m) :
    pull (e.trans e') m χ = pull e m (pull e' m χ) :=
  Subtype.ext (MonoidHom.ext fun _ => rfl)

@[simp] theorem pull_symm (m : ℕ) (χ : ExactUnitCharacters E m) :
    pull e m (pull e.symm m χ) = χ := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro u
  rw [pull_apply, pull_apply]
  exact congrArg χ.val (Subtype.ext (Units.ext (e.symm_apply_apply (u.val : E))))

@[simp] theorem symm_pull (m : ℕ) (χ : ExactUnitCharacters D m) :
    pull e.symm m (pull e m χ) = χ :=
  pull_symm e.symm m χ

/-- Exact unit characters are identified contravariantly. -/
def pullEquiv (m : ℕ) : ExactUnitCharacters D m ≃ ExactUnitCharacters E m where
  toFun := pull e m
  invFun := pull e.symm m
  left_inv := symm_pull e m
  right_inv := pull_symm e m

@[simp] theorem pullEquiv_apply (m : ℕ) (χ : ExactUnitCharacters D m) :
    pullEquiv e m χ = pull e m χ := rfl

theorem pull_injective (m : ℕ) : Function.Injective (pull e m) :=
  (pullEquiv e m).injective

end

end GL3LLC.TameUnitTransport
