import GL3LLC.FourierNumerical
import GL3LLC.FourierUnramified

/-!
# The local Fourier determinant and the numerical functional

Use Laumon's classical theorem on the determinant of first vanishing
cycles for finite-image Galois modules, then prove the change of
normalization for smooth Weil representations. This also applies
to a reducible module admitting a single finite-image twist.

Laumon (1987), Théorème 3.5.1.1 p. 196, equivalently 3.6.2(i)a,
with the modified local constant of §3.1.5. The measure gives the
integers volume one (3.1.5.8). At conductor zero it is self-dual.
The modified constant is det(−Fr | V^I) times the usual constant
at s = 0, as in Abbes–Saito (2010), (8.3.5), (9.1.3).
The rank of the transform is given by Laumon 2.4.3(i)b, with
the conductor convention of (3.1.5.2) applied to the direct image
of the generic representation, whose special stalk is V^I.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil MonomialInduction CubicInductionConstant

noncomputable section

variable (k : Type) [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

/-- Additive character of the constants via the absolute trace. -/
def residuePsi : FiniteAddChar k :=
  letI := ZMod.algebra k p
  traceAddChar (ZMod p) k ψ

include hψ in
theorem residuePsi_ne_one : residuePsi k ψ ≠ 1 := by
  letI := ZMod.algebra k p
  exact (traceAddChar_ne_one_iff (ZMod p) k ψ).mpr hψ

def dt (hψ : ψ ≠ 1) : LocalAddCharData k⸨X⸩ :=
  psiDt k (residuePsi k ψ) (residuePsi_ne_one k ψ hψ)

theorem dt_conductor : (dt k ψ hψ).conductor = 0 := rfl

/-- Choose a geometric Frobenius lift in the specific reciprocity
class of the Laurent parameter, for both source and target. -/
def atParameter : W k⸨X⸩ := ((reciprocity k⸨X⸩).1 (parameterUnit k)).choose

theorem atParameter_rec : recMap k⸨X⸩ (atParameter k) = parameterUnit k :=
  ((reciprocity k⸨X⸩).1 (parameterUnit k)).choose_spec

theorem atParameter_ord : ord k⸨X⸩ (recMap k⸨X⸩ (atParameter k) : k⸨X⸩) = 1 := by
  rw [atParameter_rec,parameterUnit_ord]

variable (V : FDRep ℂ (W k⸨X⸩)) (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V)
  (hf : Set.Finite (Set.range V.ρ))

namespace Laumon

/-- Laumon 2.4.3(i)b, with both expressions for the total dimension. -/
axiom cycles_rank_zero (hψ : ψ ≠ 1) (hs : smooth k⸨X⸩ V)
    (hf : Set.Finite (Set.range V.ρ)) :
    let r := Module.finrank ℂ (cycles k ψ .zero V)
    r = Module.finrank ℂ V + swan k⸨X⸩ V ∧
    r = artinConductor k⸨X⸩ V + Module.finrank ℂ (inertiaFixed k⸨X⸩ V)

/-- Laumon 3.5.1.1, for finite image, with the sign inside the determinant. -/
axiom cycles_det (hψ : ψ ≠ 1) (hs : smooth k⸨X⸩ V)
    (hf : Set.Finite (Set.range V.ρ)) (g : W k⸨X⸩)
    (hg : recMap k⸨X⸩ g = parameterUnit k) :
    LinearMap.det (-(cycles k ψ .zero V).ρ g) =
      LinearMap.det (-inertiaFixedAction k⸨X⸩ V g) * epsilon k⸨X⸩ V (dt k ψ hψ) 0

end Laumon

/-- The transform with a specified normalizing line. -/
def fromTwist (μ : W k⸨X⸩ →* ℂˣ) : FDRep ℂ (W k⸨X⸩) :=
  twist (Laumon.cycles k ψ .zero (twist V μ)) μ⁻¹

/-- The two local Fourier functionals at the chosen uniformizer. -/
def fourierD (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V) : ℂ :=
  (determinantCharacter (transform k ψ .zero V hs hi) (atParameter k) : ℂ)

def phi (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V) : ℂ :=
  (-1 : ℂ) ^ (Module.finrank ℂ V + swan k⸨X⸩ V) * fourierD k ψ V hs hi

section Twist

variable (μ : W k⸨X⸩ →* ℂˣ) (hu : unramified k⸨X⸩ μ)
  (hfin : Set.Finite (Set.range (twist V μ).ρ))

include hu hs in
theorem numerical_unramified (g : W k⸨X⸩) (hg : recMap k⸨X⸩ g = parameterUnit k) :
    numerical k⸨X⸩ (twist V μ) (dt k ψ hψ) g =
      (μ g : ℂ) ^ (artinConductor k⸨X⸩ V + Module.finrank ℂ (inertiaFixed k⸨X⸩ V)) *
        numerical k⸨X⸩ V (dt k ψ hψ) g := by
  obtain ⟨t,ht⟩ := (frobenius_degree k⸨X⸩).1
  have ho : ord k⸨X⸩ (recMap k⸨X⸩ g : k⸨X⸩) = 1 := by rw [hg,parameterUnit_ord]
  rw [numerical, numerical, inertia_det_twist _ V μ hu,
    artin_unramified_twist _ V hs (dt k ψ hψ) μ hu, central_unramified _ V hs _ μ hu t ht,
    unramified_frobenius _ μ hu g ho t ht, dt_conductor, mul_zero, add_zero, zpow_neg,
    inv_zpow, inv_inv, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, pow_add]
  ring

include hs hu hfin hψ in
theorem total_rank :
    let r := Module.finrank ℂ (fromTwist k ψ V μ)
    r = Module.finrank ℂ V + swan k⸨X⸩ V ∧
    r = artinConductor k⸨X⸩ V + Module.finrank ℂ (inertiaFixed k⸨X⸩ V) := by
  have h := Laumon.cycles_rank_zero k ψ (twist V μ) hψ
    (smooth_unramified_twist _ _ hs _ hu) hfin
  dsimp only at h
  rw [swan_unramified _ V hs (dt k ψ hψ) μ hu, artin_unramified_twist _ V hs (dt k ψ hψ) μ hu,
    finrank_twist, inertia_fixed_twist _ V μ hu] at h
  exact h

include hs hu hfin hψ in
/-- Comparing the actual determinant after undoing any unramified
normalization with the normalized central value on the original module. -/
theorem fromTwist_numerical (g : W k⸨X⸩) (hg : recMap k⸨X⸩ g = parameterUnit k) :
    (-1 : ℂ) ^ (Module.finrank ℂ V + swan k⸨X⸩ V) *
      (determinantCharacter (fromTwist k ψ V μ) g : ℂ) =
      numerical k⸨X⸩ V (dt k ψ hψ) g := by
  let R := Laumon.cycles k ψ .zero (twist V μ)
  obtain ⟨hr,ha⟩ := total_rank k ψ hψ V hs μ hu hfin
  change Module.finrank ℂ R = _ at hr ha
  have h := Laumon.cycles_det k ψ (twist V μ) hψ
    (smooth_unramified_twist _ _ hs _ hu) hfin g hg
  rw [← numerical_eq _ _ _ (dt_conductor k ψ hψ), numerical_unramified k ψ hψ V hs μ hu g hg,
    ← ha] at h
  have he : (-1 : ℂ) ^ Module.finrank ℂ R * (determinantCharacter R g : ℂ) =
      (μ g : ℂ) ^ Module.finrank ℂ R * numerical k⸨X⸩ V (dt k ψ hψ) g := by
    rw [← show LinearMap.det (R.ρ g) = (determinantCharacter R g : ℂ) from rfl,
      ← LinearMap.det_smul,neg_one_smul]
    exact h
  rw [← hr, fromTwist,determinantCharacter_twist,MonoidHom.mul_apply,
    Units.val_mul,MonoidHom.pow_apply,MonoidHom.inv_apply, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, ← mul_assoc]
  change (-1 : ℂ) ^ Module.finrank ℂ R * (determinantCharacter R g : ℂ) * _ = _
  rw [he, mul_right_comm,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (μ g).ne_zero),one_mul]

end Twist

include hs hi hψ in
/-- Equality of the two functionals for an arbitrary irreducible
smooth complex Weil representation, with its inertia correction. -/
theorem phi_numerical :
    phi k ψ V hs hi = numerical k⸨X⸩ V (dt k ψ hψ) (atParameter k) := by
  obtain ⟨hu,_,hf⟩ := normalize_spec k V hs hi
  exact fromTwist_numerical k ψ hψ V hs _ hu hf _ (atParameter_rec k)

end
end GL3LLC.Fourier
