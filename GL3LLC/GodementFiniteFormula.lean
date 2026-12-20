import GL3LLC.GodementIntegrals

/-!
# The finite formula from the functional equation

The representatives may be any disjoint family of cosets covering the
nonzero part of the dual integrand. At odd depth one coset suffices.
The even normalization is the factor q^(-3/2).
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.GodementJacquet

open Section17IwahoriPowers IwahoriUnits IwahoriCosetIntegral
open Section17Supercuspidal Section17ClassicalDepth AutomorphicVolumePower EpsilonPower

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type} [AddCommGroup V] [Module ℂ V]

def normalizer (S : ℕ) : ℂ :=
  if Even S then ((Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹) ^ 3 else 1

theorem swan_of_formula (ρ : Representation ℂ (Group3 F) V)
    (ψ : LocalAddCharData F) (S : ℕ) (z : ℂ)
    (h : ∀ s, epsilon F ρ ψ s = z * power F (S : ℤ) s) :
    swanConductor F ρ = S := by
  exact_mod_cast exponent_recovery F (m := (swanConductor F ρ : ℤ)) (central F ρ ψ).ne_zero h

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ρ : Representation ℂ (Group3 F) V) (hρ : IsSupercuspidal ρ)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

include E hdeg hres pi hpi hρ hψ in
set_option maxHeartbeats 1200000 in
theorem finite_formula {ι : Type} [Fintype ι]
    (S : ℕ) (N R : ℤ) (hn' : N = ((S / 2 + 1 : ℕ) : ℤ))
    (he : R = (S : ℤ) + 1 - N) (hr : 0 < R) (hn : 0 < N)
    (b : Group3 F) (hb : InIwahoriPower F (-(S : ℤ)) b.val)
    (hi : InIwahoriPower F (S : ℤ) (b⁻¹).val)
    (hd : ord F b.val.det = ((-(S : ℤ)) : WithTop ℤ))
    (f : Group3 F → ℂ) (hf : LinearPhase F ψ b N hn f) (hcoeff : IsCoefficient F ρ f)
    (y : ι → Group3 F) (hy : ∀ i, y i ∈ U F R hr)
    (hsep : ∀ i j, (y i)⁻¹ * y j ∈ U F N hn → i = j)
    (hcover : ∀ g ∈ U F R hr, f (b*g)⁻¹ ≠ 0 → ∃ i, (y i)⁻¹ * g ∈ U F N hn) :
    ∀ s, epsilon F ρ ψ s = (normalizer F S * ∑ i, summand F ψ b f (y i)) *
      power F (S : ℤ) s := by
  letI : MeasurableSpace (Mat F) := borel _
  letI : BorelSpace (Mat F) := ⟨rfl⟩
  letI : MeasurableSpace (Group3 F) := borel _
  letI : BorelSpace (Group3 F) := ⟨rfl⟩
  obtain ⟨μ, dg, hμ, hdg, hdual, hfe⟩ := functional_equation F ρ hρ ψ hψ
  have heq := hfe _ f (test_schwartz F ψ hψ N 1 b.val) hcoeff
  obtain ⟨hs, hint, hz⟩ := primal F ψ dg N hn b f hf
  obtain ⟨hs', hint', hz'⟩ := dual F ψ dg hψ μ (S : ℤ) N R he hr hn (by omega)
    b hb hi hd f hf y hy hsep hcover
  have hv : (μ.real (layer F N) : ℂ) = vol F N :=
    IwahoriVolume.volume F E hdeg hres pi hpi μ (by
      simpa only [sub_zero, layer] using dual_volume F ψ hψ μ hdual 0) N
  have hne : (dg.real (U F N hn : Set (Group3 F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (measureReal_U_ne_zero F dg N hn)
  intro s
  have h := heq 0 (S : ℤ) hs hs' hint hint' s
  rw [hz, hz', hv, Int.cast_zero, zero_mul, Complex.cpow_zero, mul_one,
    Int.cast_natCast] at h
  have hp : vol F N * (residueCard F : ℂ) ^ ((S : ℂ) * (2 - s)) =
      power F (S : ℤ) s * normalizer F S := hn'.symm ▸ vol_mul_power F S s
  apply mul_right_cancel₀ hne
  rw [← h]
  calc
    _ = (vol F N * (residueCard F : ℂ) ^ ((S : ℂ) * (2 - s))) *
        (∑ i, summand F ψ b f (y i)) * (dg.real (U F N hn : Set (Group3 F)) : ℂ) := by ring
    _ = _ := by rw [hp]; ring

include E hdeg hres pi hpi hρ hψ in
theorem odd_formula (S : ℕ) (ho : Odd S)
    (N : ℤ) (hn' : N = ((S / 2 + 1 : ℕ) : ℤ)) (hn : 0 < N)
    (b : Group3 F) (hb : InIwahoriPower F (-(S : ℤ)) b.val)
    (hi : InIwahoriPower F (S : ℤ) (b⁻¹).val)
    (hd : ord F b.val.det = ((-(S : ℤ)) : WithTop ℤ))
    (f : Group3 F → ℂ) (hf : LinearPhase F ψ b N hn f) (hcoeff : IsCoefficient F ρ f) :
    ∀ s, epsilon F ρ ψ s = (ψ.character b.val.trace : ℂ) * f b⁻¹ * power F (S : ℤ) s := by
  have he : N = (S : ℤ) + 1 - N := by obtain ⟨k, hk⟩ := ho; omega
  have h := finite_formula F E hdeg hres pi hpi ρ hρ ψ hψ S N N hn' he hn hn b hb hi hd f
    hf hcoeff (fun _ : Unit => 1) (fun _ => (U F N hn).one_mem)
    (fun i j _ => Subsingleton.elim i j) (fun g hg _ => ⟨(), by simpa⟩)
  simpa [normalizer, Nat.not_even_iff_odd.mpr ho, summand] using h

end
end GL3LLC.GodementJacquet
