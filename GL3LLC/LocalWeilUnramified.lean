import GL3LLC.ClassicalWeilInertia
import GL3LLC.LocalWeilFrobenius
import GL3LLC.CoprimeRestriction
import GL3LLC.CubicWeilFactors

/-!
# Inertia and unramified normalization

For lem:general-inertia we can detect the obstruction directly with
unramified twists. The order of such a self-twist divides the rank by
the determinant and the Artin conductor by the epsilon twist law. A
proper invariant subspace on inertia would produce a nontrivial such
twist by the cyclic restriction argument.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory MonomialInduction CyclicRestriction

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def unramified (φ : W F →* ℂˣ) : Prop := ∀ g ∈ inertia F, φ g = 1

theorem exists_unramified (z : ℂˣ) :
    ∃ φ : W F →* ℂˣ, unramified F φ ∧ ∀ t ∈ frobeniusLifts F, φ t = z := by
  obtain ⟨d, hd, ht⟩ := (frobenius_degree F).2
  refine ⟨(zpowersHom ℂˣ z).comp d, fun g hg => ?_, fun t h => ?_⟩
  · rw [← hd] at hg
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  · rw [MonoidHom.comp_apply, ht t h]
    change z ^ (1 : ℤ) = z
    rw [zpow_one]

theorem unramified_eq_one (φ : W F →* ℂˣ) (hφ : unramified F φ)
    (t : W F) (ht : t ∈ frobeniusLifts F) (he : φ t = 1) : φ = 1 := by
  apply MonoidHom.ext
  intro g
  obtain ⟨k, h, hh, rfl⟩ := exists_zpow_mul_inertia F t ht g
  rw [map_mul, map_zpow, he, hφ h hh, one_zpow, one_mul, MonoidHom.one_apply]

variable (V : FDRep ℂ (W F))

theorem smooth_unramified_twist (hV : smooth F V)
    (φ : W F →* ℂˣ) (hφ : unramified F φ) : smooth F (twist V φ) := by
  obtain ⟨S, hS⟩ := hV
  refine ⟨S, fun g hg => ?_⟩
  have hI := (mem_inertia F g).mpr (small_mono F (Finset.empty_subset S) hg)
  change (φ g : ℂ) • V.ρ g = (1 : Module.End ℂ V)
  rw [hφ g hI, Units.val_one, one_smul, hS g hg]

/-- Normalizing a scalar power of Frobenius gives an unramified twist
with finite image. -/
theorem exists_finite_unramified_twist (hV : smooth F V) (hi : Irreducible F V) :
    ∃ φ : W F →* ℂˣ, unramified F φ ∧ smooth F (twist V φ) ∧
      Set.Finite (Set.range (twist V φ).ρ) := by
  obtain ⟨t, ht⟩ := (frobenius_degree F).1
  obtain ⟨r, hr, z, hz⟩ := exists_frobenius_scalar_pow F V hV hi t ht
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ)⁻¹ hr
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hr.ne'] at hx
    exact (inv_ne_zero z.ne_zero) hx.symm
  obtain ⟨φ, hφ, he⟩ := exists_unramified F (Units.mk0 x hx0)
  have hs := smooth_unramified_twist F V hV φ hφ
  refine ⟨φ, hφ, hs, finite_image_of_frobenius_pow F _ hs t ht r hr ?_⟩
  change ((φ t : ℂ) • V.ρ t) ^ r = (1 : Module.End ℂ V)
  rw [he t ht, Units.val_mk0, smul_pow, hz, hx, inv_smul_smul₀ z.ne_zero]

/-- The determinant kills the rank contribution in the unramified
twist law, regardless of the additive conductor. -/
theorem self_twist_artin (ψ : LocalAddCharData F) (hV : smooth F V)
    (φ : W F →* ℂˣ) (hφ : unramified F φ) (h : Nonempty (V ≅ twist V φ))
    (t : W F) (ht : t ∈ frobeniusLifts F) :
    φ t ^ artinConductor F V = 1 := by
  have hd : φ t ^ Module.finrank ℂ V = 1 := by
    rw [← MonoidHom.pow_apply, SelfTwist.pow_finrank V φ h, MonoidHom.one_apply]
  obtain ⟨i⟩ := h
  have he := epsilon_iso F _ _ hV (smooth_unramified_twist F V hV φ hφ) i ψ (1 / 2)
  rw [epsilon_half, epsilon_half, central_unramified F V hV ψ φ hφ t ht,
    zpow_neg, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hd, one_zpow, mul_one] at he
  have he' := (Units.ext he).symm
  exact inv_eq_one.mp (mul_left_cancel (he'.trans (mul_one _).symm))

theorem no_unramified_self_twist (ψ : LocalAddCharData F)
    (hV : smooth F V) (hi : Irreducible F V)
    (hcop : (Module.finrank ℂ V).Coprime (swan F V))
    (φ : W F →* ℂˣ) (hφ : unramified F φ) (h : Nonempty (V ≅ twist V φ)) :
    φ = 1 := by
  obtain ⟨t, ht⟩ := (frobenius_degree F).1
  apply unramified_eq_one F φ hφ t ht
  have hd : φ t ^ Module.finrank ℂ V = 1 := by
    rw [← MonoidHom.pow_apply, SelfTwist.pow_finrank V φ h, MonoidHom.one_apply]
  have ha := self_twist_artin F V ψ hV φ hφ h t ht
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi.2) with hn | hn
  · have hw : φ t ^ swan F V = 1 := by
      rw [swan_of_irreducible F V hi hn]
      by_cases hle : Module.finrank ℂ V ≤ artinConductor F V
      · rw [← Nat.add_sub_of_le hle, pow_add, hd, one_mul] at ha
        exact ha
      · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
    apply orderOf_eq_one_iff.mp
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd) (orderOf_dvd_of_pow_eq_one hw)
  · rw [← hn, pow_one] at hd
    exact hd

def irreducibleOnInertia : Prop :=
  (∀ U : Submodule ℂ V, (∀ g ∈ inertia F, ∀ v ∈ U, V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    0 < Module.finrank ℂ V

theorem irreducible_inertia (ψ : LocalAddCharData F)
    (hV : smooth F V) (hi : Irreducible F V)
    (hcop : (Module.finrank ℂ V).Coprime (swan F V)) :
    irreducibleOnInertia F V := by
  refine ⟨fun U hU => ?_, hi.2⟩
  by_contra! h
  obtain ⟨t, ht⟩ := (frobenius_degree F).1
  obtain ⟨φ, hne, hφ, he⟩ := exists_self_twist V (inertia F)
    (finite_inertia_image F V hV) t (exists_zpow_mul_inertia F t ht) hi.1 U hU h.1 h.2
  rw [no_unramified_self_twist F V ψ hV hi hcop φ hφ he] at hne
  exact hne rfl

end
end GL3LLC.LocalWeil
