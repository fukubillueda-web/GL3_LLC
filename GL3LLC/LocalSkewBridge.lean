import GL3LLC.LocalSkewType

/-!
# Comparison of the phases and restrictions

Trace and determinant are preserved by the integral conjugation.
The coefficient of the linear character is multiplication by a torus
element, so its split form is diagonal. The last congruence subgroup
acts through the determinant twist by inflation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Skew

noncomputable section
open DVR
open scoped Matrix Classical

namespace Chart

variable {F L : Type} [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  {r M : ℕ} (C : Chart F L r M)

local notation "k" => ResidueField F
local notation "l" => ResidueField L
local notation "c₁" => algebraMap (ResidueField F) (ResidueField L)



open LocalWeil ArtinTraceCharacter

attribute [local instance] DVR.fintypeR

def extend (f : R F M → ℂ) : R L M → ℂ := Function.extend C.D.i f (fun _ => 0)

theorem extend_base (f : R F M → ℂ) (a : R F M) : C.extend f (C.D.i a) = f a :=
  C.D.inj.extend_apply _ _ _

theorem extend_trace (f : R F M → ℂ) (A : Matrix3 (R F M)) :
    C.extend f (C.D.split A).trace = f A.trace := by rw [Frame.trace,C.extend_base]

theorem extend_mul (f : R F M → ℂ) (β : R L M) (A : Matrix3 (R F M)) :
    C.extend f (C.J.diagonal β * (C.D.split A-1)).trace =
      f (C.D.mult β * (A-1)).trace := by
  rw [← C.extend_trace f (C.D.mult β * (A-1)),map_mul,map_sub,map_one,Frame.split_mult]
  rfl

variable (π : Fˣ) (hπ : ord F (π:F) = 1) (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

def fourier := C.extend (fun a => (Top.additive F M π ψ a:ℂ))

theorem phase (X : GM F M) :
    matrixPhase F M π ψ 0 X = C.fourier π ψ (C.D.split X.val).trace := by
  rw [matrix_phase,fourier,C.extend_trace]

theorem kernel (X : GM F M) (hk : reduction F M r C.hm.le X = 1) : X ∈ C.H := by
  apply principal_mem
  have h := reduction_le F M r C.hm.le (Nat.div_le_self _ 2) (X := X) (Y := 1)
    (by rw [map_one,hk])
  rw [map_one] at h
  exact h

omit [Module.Finite F L] [IsGalois F L] in
theorem shift_kernel (u : Matrix3 k) :
    reduction F M r C.hm.le (Top.matrixShift F M C.two π hπ u) = 1 := by
  have hx (z : k) : proj F M r C.hm.le (Top.insert F M C.two π hπ z) = 0 := by
    rw [proj_zero]
    change r ≤ depth F M (red F M (Top.scale F M π hπ * teichmuller F z))
    rw [le_depth]
    have hu : (teichmuller F z:F) ∈ lattice F 0 :=
      (mem_lattice_zero_iff F).mpr (teichmuller F z).property
    have hv := mul_mem_lattice F (Top.scale_mem F M C.two π hπ) hu
    have := C.hm
    exact ⟨C.hm.le,lattice_antitone F (by omega) hv⟩
  apply Units.ext
  change (proj F M r C.hm.le).mapMatrix (1 + u.map (Top.insert F M C.two π hπ)) = 1
  rw [map_add,map_one]
  have hz : (proj F M r C.hm.le).mapMatrix (u.map (Top.insert F M C.two π hπ)) = 0 :=
    Matrix.ext fun i j => hx (u i j)
  rw [hz,add_zero]

theorem translation (ν : ContinuousQuasiChar F)
    (hν : (canonicalLocalQuasiCharData F ν).conductor ≤ M)
    {ρ : FDRep ℂ (GM F M)} (A : C.Model (determinant F M C.pos ν hν) ρ)
    (a : GM F M) (u : Matrix3 k) (v : (ringOfIntegers F)ˣ)
    (hv : red F M v = (Top.matrixShift F M C.two π hπ u).val.det) :
    ρ.character (a * Top.matrixShift F M C.two π hπ u) =
        (ν ((unitGroupMulEquivRingOfIntegers F).symm v).val:ℂ)⁻¹ * ρ.character a := by
  rw [A.twist C.kernel _ _ (C.shift_kernel π hπ u),determinant_red _ _ _ _ _ v _ hv]
  rfl

section Torus

variable (χ : LocalQuasiCharData L) (C : Chart F L r χ.conductor)
local notation "m₀" => LocalQuasiCharData.conductor χ

theorem torus_fourier (t : Torus L χ) :
    torusPhase L χ (traceAddCharData F L ψ) (denominator F L C.he π hπ χ ψ hψ) t =
      C.fourier π ψ (C.J.tr (torus L χ C.pos t)) := by
  rw [← torus_phase F L C.g C.hdeg C.hres C.he C.hg χ π hπ ψ hψ C.pos t,C.phase,
    Frame.split_embed]
  exact congrArg (C.fourier π ψ) (C.J.trace_diagonal _)

theorem inverse_twist (ξ : ContinuousQuasiChar L)
    (hξ : (canonicalLocalQuasiCharData L ξ).conductor ≤ m₀)
    (ν : ContinuousQuasiChar F) (hχ : χ.character = ξ * ν.compNorm)
    (η : R L m₀ →* ℂ)
    (hη : ∀ u : unitFiltration F 0, η (unitMap F L m₀ u) = (ν u.val:ℂ)⁻¹)
    (t : Torus L χ) :
    (quasiCharOnUnitQuotient χ t:ℂ)⁻¹ =
      inverse L m₀ C.pos ξ hξ (torus L χ C.pos t) * η (C.J.nm (torus L χ C.pos t)) := by
  obtain ⟨u,rfl⟩ := unitFiltrationQuotientMk_surjective L (Nat.zero_le m₀) t
  let v := unitGroupMulEquivRingOfIntegers L u
  have hv := torus_mk L χ C.pos u
  rw [quasiCharOnUnitQuotient_mk,hχ,ContinuousQuasiChar.mul_apply,Units.val_mul,
    inverse_red L m₀ C.pos ξ hξ v _ hv.symm,hv]
  change _ = unitValue L ξ v * η (red L m₀ v * sigma F L m₀ C.g (red L m₀ v) *
    sigma F L m₀ C.g (sigma F L m₀ C.g (red L m₀ v)))
  rw [norm_twist F L m₀ C.g C.hdeg C.hg ν η hη,unitValue,unitValue,show
    (unitGroupMulEquivRingOfIntegers L).symm v = u from MulEquiv.symm_apply_apply _ _,
    mul_inv]

end Torus

end Chart
end
end GL3LLC.LocalUnram.Skew

