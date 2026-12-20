import GL3LLC.FourierTamePower

/-!
# Totally ramified power extensions with prescribed leading residue

For a residue unit a, substitute t = a⁻¹uⁿ. The substitution exhibits the
degree-n extension with uniformizer satisfying uⁿ = [a]t.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open HahnSeries LaurentEmbedding CloseFields

noncomputable section

variable {k : Type} [Field k]

def powerParam (n : ℕ) (a : kˣ) : k⸨X⸩ := single (n : ℤ) ((a⁻¹ : kˣ) : k)

theorem powerParam_order (n : ℕ) (a : kˣ) : (powerParam n a).order = (n : ℤ) :=
  order_single (a⁻¹ : kˣ).ne_zero

theorem powerParam_positive (n : ℕ) (hn : 0 < n) (a : kˣ) : 0 < (powerParam n a).order := by
  rw [powerParam_order]
  exact_mod_cast hn

variable [Finite k]

/-- The coefficient in the constant field corresponding to a residue unit. -/
def powerCoefficient (a : (ResidueField k⸨X⸩)ˣ) : kˣ :=
  Units.map (laurentResidue k).symm.toRingHom.toMonoidHom a

theorem powerCoefficient_teichmuller (a : (ResidueField k⸨X⸩)ˣ) :
    (teichmuller k⸨X⸩ a : k⸨X⸩) = C (powerCoefficient a : k) := by
  have h : laurentResidue k (powerCoefficient a : k) = (a : ResidueField k⸨X⸩) :=
    (laurentResidue k).apply_symm_apply _
  rw [← h, laurent_teichmuller, laurentIntegers_coe, ofPowerSeries_C]

abbrev PowerField (n : ℕ) (hn : 0 < n) (a : (ResidueField k⸨X⸩)ˣ) :=
  Extension (powerParam n (powerCoefficient a)) (powerParam_positive n hn (powerCoefficient a))

namespace PowerField

variable (n : ℕ) (hn : 0 < n) (a : (ResidueField k⸨X⸩)ˣ)

theorem degree : Module.finrank k⸨X⸩ (PowerField n hn a) = n := by
  rw [Extension.degree, powerParam_order, Int.toNat_natCast]

theorem ramification : ramificationIndex k⸨X⸩ (PowerField n hn a) = n := by
  rw [Extension.ramification, powerParam_order, Int.toNat_natCast]

theorem residue : residueDegree k⸨X⸩ (PowerField n hn a) = 1 :=
  Extension.residue _ _

theorem separable [CharP k 3] (hp : ¬ 3 ∣ n) :
    Algebra.IsSeparable k⸨X⸩ (PowerField n hn a) :=
  Extension.separable_of_tame _ _ n (powerParam_order n _) hp

def uniformizer : (PowerField n hn a)ˣ :=
  Units.map (Extension.identify _ (powerParam_positive n hn (powerCoefficient a))).toMonoidHom
    (parameterUnit k)

theorem uniformizer_ord : ord (PowerField n hn a) (uniformizer n hn a : PowerField n hn a) = 1 :=
  parameterUnit_ord k

theorem uniformizer_pow :
    (uniformizer n hn a : PowerField n hn a)^n = algebraMap k⸨X⸩ (PowerField n hn a)
      ((teichmuller k⸨X⸩ a : k⸨X⸩) * (parameterUnit k : k⸨X⸩)) := by
  rw [powerCoefficient_teichmuller, parameterUnit_val, Extension.algebraMap_apply,
    map_mul, embed_C, embed_X]
  change (Extension.identify _ (powerParam_positive n hn (powerCoefficient a)) (single 1 1)) ^ n =
    Extension.identify _ _ _
  rw [← map_pow, monomial_pow, C_apply]
  congr 1
  rw [powerParam, single_mul_single, zero_add, Units.mul_inv]

theorem exists_uniformizer :
    ∃ u : (PowerField n hn a)ˣ, ord (PowerField n hn a) (u : PowerField n hn a) = 1 ∧
      (u : PowerField n hn a)^n = algebraMap k⸨X⸩ (PowerField n hn a)
        ((teichmuller k⸨X⸩ a : k⸨X⸩) * (parameterUnit k : k⸨X⸩)) :=
  ⟨uniformizer n hn a, uniformizer_ord n hn a, uniformizer_pow n hn a⟩

theorem residueCard_eq : residueCard (PowerField n hn a) = residueCard k⸨X⸩ := rfl

def basis : PowerBasis k⸨X⸩ (PowerField n hn a) :=
  powerBasis _ (powerParam_positive n hn (powerCoefficient a))
    (Extension.identify _ _) (Extension.algebraMap_apply _ _)

theorem basis_gen : (basis n hn a).gen = (uniformizer n hn a : PowerField n hn a) := rfl

theorem minpoly_uniformizer :
    minpoly k⸨X⸩ (uniformizer n hn a : PowerField n hn a) =
      Polynomial.X ^ n - Polynomial.C
        ((teichmuller k⸨X⸩ a : k⸨X⸩) * (parameterUnit k : k⸨X⸩)) := by
  let pb := basis n hn a
  change minpoly k⸨X⸩ pb.gen = _
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
    (Polynomial.monic_X_pow_sub_C _ hn.ne')
  · apply minpoly.dvd
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
    exact uniformizer_pow n hn a
  rw [Polynomial.natDegree_X_pow_sub_C, pb.natDegree_minpoly, ← pb.finrank, degree n hn a]

end PowerField
end
end GL3LLC.Fourier
