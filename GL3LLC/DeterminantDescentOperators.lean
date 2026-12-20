import GL3LLC.CyclicRestriction

/-!
# Intertwiners with a specified determinant

For the determinant descent proposition, choose an intertwiner on each
coset with the desired determinant. Extend it across the coset using the
given representation of the normal subgroup. The two multiplication laws
with subgroup elements will allow the scalar discrepancy to descend to
the quotient.
-/

namespace GL3LLC.DeterminantDescent

open CubicInductionConstant

noncomputable section

variable {G : Type} [Group G] {N : Subgroup G} (V : FDRep ℂ N)

/-- Scalars acting on the space of the subgroup representation. -/
def scalar : ℂˣ →* (Module.End ℂ V)ˣ :=
  Units.map (algebraMap ℂ (Module.End ℂ V)).toMonoidHom

theorem scalar_val (c : ℂˣ) :
    (scalar V c).val = (c : ℂ) • (1 : Module.End ℂ V) :=
  Algebra.algebraMap_eq_smul_one _

theorem scalar_commute (c : ℂˣ) (A : (Module.End ℂ V)ˣ) :
    Commute (scalar V c) A :=
  Units.ext (Algebra.commutes (c : ℂ) A.val)

theorem scalar_injective [Nontrivial V] : Function.Injective (scalar V) := by
  intro a b hab
  have h := congrArg Units.val hab
  rw [scalar_val, scalar_val] at h
  exact Units.ext (smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ V) ≠ 0) h)

/-- Determinant on invertible endomorphisms. -/
def det : (Module.End ℂ V)ˣ →* ℂˣ := Units.map LinearMap.det

theorem det_scalar (c : ℂˣ) :
    det V (scalar V c) = c ^ Module.finrank ℂ V := by
  apply Units.ext
  change LinearMap.det (scalar V c).val = _
  rw [scalar_val, LinearMap.det_smul, map_one, mul_one, Units.val_pow_eq_pow_val]

theorem det_restriction (x : N) :
    det V (V.ρ.toHomUnits x) = determinantCharacter V x := by
  apply Units.ext
  rfl

/-- An operator implements the conjugation action of `g` on the subgroup. -/
def Intertwines (g : G) (A : (Module.End ℂ V)ˣ) : Prop :=
  ∀ x y : N, g * x.val = y.val * g → A * V.ρ.toHomUnits x = V.ρ.toHomUnits y * A

theorem intertwines_subgroup (x : N) : Intertwines V x.val (V.ρ.toHomUnits x) := by
  intro y z h
  rw [← map_mul, ← map_mul, show x * y = z * x from Subtype.ext h]

variable {V} {g h : G} {A B : (Module.End ℂ V)ˣ}

theorem Intertwines.smul (hA : Intertwines V g A) (c : ℂˣ) :
    Intertwines V g (scalar V c * A) := by
  intro x y hxy
  rw [mul_assoc, hA x y hxy, ← mul_assoc, (scalar_commute V c _).eq, mul_assoc]

variable [N.Normal]

theorem Intertwines.mul (hA : Intertwines V g A) (hB : Intertwines V h B) :
    Intertwines V (g * h) (A * B) := by
  intro x y hxy
  let z : N := ⟨h * x.val * h⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property h⟩
  have hx : h * x.val = z.val * h := (inv_mul_cancel_right _ _).symm
  have hy : g * z.val = y.val * g := by
    apply mul_right_cancel (b := h)
    rw [mul_assoc, ← hx, ← mul_assoc, hxy, mul_assoc]
  rw [mul_assoc, hB x z hx, ← mul_assoc, hA z y hy, mul_assoc]

theorem Intertwines.compare [Nontrivial V]
    (hV : ∀ U : Submodule ℂ V, (∀ n v, v ∈ U → V.ρ n v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hA : Intertwines V g A) (hB : Intertwines V g B) :
    ∃ c : ℂˣ, A = scalar V c * B := by
  have hcomm (x : N) : (B⁻¹ * A).val * V.ρ x = V.ρ x * (B⁻¹ * A).val := by
    let y : N := ⟨g * x.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property g⟩
    have hxy : g * x.val = y.val * g := (inv_mul_cancel_right _ _).symm
    have he : B⁻¹ * V.ρ.toHomUnits y = V.ρ.toHomUnits x * B⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hB x y hxy, mul_inv_cancel_right]
    have hunit : B⁻¹ * A * V.ρ.toHomUnits x = V.ρ.toHomUnits x * (B⁻¹ * A) := by
      rw [mul_assoc, hA x y hxy, ← mul_assoc, he, mul_assoc]
    exact congrArg Units.val hunit
  obtain ⟨c, hc⟩ := CyclicRestriction.scalar_of_commuting V hV _ hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (B⁻¹ * A).ne_zero (hc.trans (zero_smul ℂ _))
  let u := Units.mk0 c hc0
  have hsc : B⁻¹ * A = scalar V u := Units.ext (hc.trans (scalar_val V u).symm)
  exact ⟨u, (inv_mul_eq_iff_eq_mul.mp hsc).trans (scalar_commute V u B).eq.symm⟩

variable (V)

omit [N.Normal] in
/-- Normalize a single intertwiner by taking a root of the determinant ratio. -/
private theorem exists_normalized (hdim : 0 < Module.finrank ℂ V)
    (hinv : ∃ A : (Module.End ℂ V)ˣ, ∀ x y : N, g * x.val = y.val * g →
      A.val * V.ρ x = V.ρ y * A.val) (w : ℂˣ) :
    ∃ A : (Module.End ℂ V)ˣ, Intertwines V g A ∧ det V A = w := by
  obtain ⟨A, hA⟩ := hinv
  have hA' : Intertwines V g A := fun x y hxy => Units.ext (hA x y hxy)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((w / det V A : ℂˣ) : ℂ) hdim
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hdim.ne'] at hc
    exact (w / det V A).ne_zero hc.symm
  let u := Units.mk0 c hc0
  have hu : u ^ Module.finrank ℂ V = w / det V A := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hc
  exact ⟨_, hA'.smul u, by rw [map_mul, det_scalar, hu, div_mul_cancel]⟩

/-- The chosen operators are exactly compatible with multiplication by
the subgroup on either side, even before removing the scalar cocycle. -/
theorem exists_operators (hdim : 0 < Module.finrank ℂ V)
    (hinv : ∀ g : G, ∃ A : (Module.End ℂ V)ˣ, ∀ x y : N,
      g * x.val = y.val * g → A.val * V.ρ x = V.ρ y * A.val)
    (ω : G →* ℂˣ) (hω : ∀ x : N, ω x.val = determinantCharacter V x) :
    ∃ T : G → (Module.End ℂ V)ˣ, (∀ g, Intertwines V g (T g)) ∧
      (∀ g, det V (T g) = ω g) ∧
      (∀ (x : N) (g : G), T (x.val * g) = V.ρ.toHomUnits x * T g) ∧
      (∀ (g : G) (x : N), T (g * x.val) = T g * V.ρ.toHomUnits x) := by
  choose B hB hdet using fun g : G => exists_normalized V hdim (hinv g) (ω g)
  let s : G → G := fun g => (QuotientGroup.mk' N g).out
  let d : G → N := fun g => ⟨(s g)⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩
  have hsd (g : G) : s g * (d g).val = g := mul_inv_cancel_left _ _
  let T : G → (Module.End ℂ V)ˣ := fun g => B (s g) * V.ρ.toHomUnits (d g)
  have hT (g : G) : Intertwines V g (T g) := by
    have h := (hB (s g)).mul (intertwines_subgroup V (d g))
    rwa [hsd] at h
  have hright (g : G) (x : N) : T (g * x.val) = T g * V.ρ.toHomUnits x := by
    have hs : s (g * x.val) = s g := by
      have hx : QuotientGroup.mk' N x.val = 1 := (QuotientGroup.eq_one_iff _).mpr x.property
      unfold s
      rw [map_mul, hx, mul_one]
    have hd : d (g * x.val) = d g * x := by
      apply Subtype.ext
      change (s (g * x.val))⁻¹ * (g * x.val) = (s g)⁻¹ * g * x.val
      rw [hs, mul_assoc]
    unfold T
    rw [hs, hd, map_mul, mul_assoc]
  refine ⟨T, hT, ?_, ?_, hright⟩
  · intro g
    unfold T
    rw [map_mul, hdet, det_restriction, ← hω, ← map_mul, hsd]
  · intro x g
    let y : N := ⟨g⁻¹ * x.val * g, Subgroup.Normal.conj_mem' inferInstance _ x.property g⟩
    have hy : g * y.val = x.val * g := by
      change g * (g⁻¹ * x.val * g) = x.val * g
      rw [← mul_assoc, mul_inv_cancel_left]
    rw [← hy, hright, hT g y x hy]

end
end GL3LLC.DeterminantDescent
