import GL3LLC.LocalSkewTorus

/-!
# Regular elements and the Galois action on the truncated torus

These definitions apply uniformly at level one and higher. The residue
test on the torus detects precisely the elements whose first two Galois
conjugates have unit difference.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.EllipticCoord
noncomputable section
open DVR Skew
open scoped Classical

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (M : ℕ) (g : L ≃ₐ[F] L) (hdeg : Module.finrank F L = 3)
  (hres : residueDegree F L = 3) (he : ramificationIndex F L = 1) (hg : g ≠ 1)
  (χ : LocalQuasiCharData L) (hm : 0 < χ.conductor)

local notation "m₀" => LocalQuasiCharData.conductor χ
local notation "D" => Skew.frame F L m₀ g hdeg hres he hg
local notation "ι" => Skew.torus L χ hm
local notation "ρ" => Skew.residue F m₀ hm
local notation "τ" => Skew.residue L m₀ hm
local notation "σ" => DVR.sigma F L m₀ g
local notation "k" => ResidueField F
local notation "l" => ResidueField L

def regularMatrix (h : 0 < M) : Finset (GM F M) :=
  Finset.univ.filter fun x => irreducibleResidue k ((Skew.residue F M h).mapMatrix x.val)

def regularTorus : Finset (Torus L χ) :=
  Finset.univ.filter fun t => nonscalarResidue k l (τ (Top.coordinate L χ t))

def act (t : Torus L χ) : Torus L χ :=
  (ι).symm (Units.map (σ).toMonoidHom (ι t))

def values (f : GM F m₀ → ℂ) (θ : Torus L χ → ℂ) : Prop :=
  ∀ t ∈ regularTorus F L χ hm, f ((D).embed (ι t)) =
    θ t + θ (act F L g χ hm t) + θ (act F L g χ hm (act F L g χ hm t))

theorem mem_regularMatrix (h : 0 < M) (x : GM F M) :
    x ∈ regularMatrix F M h ↔
      irreducibleResidue k ((Skew.residue F M h).mapMatrix x.val) := by
  simp [regularMatrix]

omit [Module.Finite F L] in
theorem mem_regularTorus (t : Torus L χ) :
    t ∈ regularTorus F L χ hm ↔ nonscalarResidue k l (τ (ι t).val) := by
  simp [regularTorus, torus_val]

omit [IsGalois F L] in
theorem act_val (t : Torus L χ) : (ι (act F L g χ hm t)).val = σ (ι t).val := by
  rw [act, MulEquiv.apply_symm_apply]
  rfl

theorem res_onto (h : 0 < M) : Function.Surjective (Skew.residue L M h) :=
  Ideal.Quotient.factor_surjective _

theorem res_local (h : 0 < M) : IsLocalHom (Skew.residue L M h) :=
  ⟨fun x hx => (Skew.isUnit_iff L M h x).mpr hx.ne_zero⟩

theorem res_nilpotent (h : 0 < M) (x : R L M) (hx : Skew.residue L M h x = 0) :
    IsNilpotent x := by
  obtain ⟨x, rfl⟩ := CloseFields.reduce_surjective L M x
  have hx' : x ∈ IsLocalRing.maximalIdeal (ringOfIntegers L) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx
  refine ⟨M, ?_⟩
  change (red L M x)^M = 0
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx' M)

omit [Module.Finite F L] in
theorem res_base (h : 0 < M) :
    (Skew.residue L M h).comp (baseMap F L M he) =
      (algebraMap k l).comp (Skew.residue F M h) := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := CloseFields.reduce_surjective F M x
  change Skew.residue L M h (baseMap F L M he (red F M x)) = _
  rw [base_red, Skew.residue_red]
  exact (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation F) (ValuativeRel.valuation L) x).symm

omit [IsGalois F L] in
theorem res_sigma (h : 0 < M) (x : R L M) :
    Skew.residue L M h (sigma F L M g x) =
      BoundaryResidueAction.action F L g (Skew.residue L M h x) := by
  obtain ⟨x, rfl⟩ := CloseFields.reduce_surjective L M x
  rfl

include hdeg hg in
theorem nonscalar_moved (h : 0 < M) (x : R L M)
    (hx : nonscalarResidue k l (Skew.residue L M h x)) :
    IsUnit (sigma F L M g x - x) := by
  rw [Skew.isUnit_iff L M h, map_sub, res_sigma, sub_ne_zero]
  intro hfix
  letI : Algebra k l := (extensionResidueMap F L).toAlgebra
  have h₁ (s : L ≃ₐ[F] L) : BoundaryResidueAction.action F L s (Skew.residue L M h x) =
      Skew.residue L M h x := by
    have hs := Finset.mem_univ s
    rw [Skew.enum F L g hdeg hg] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · rw [map_one]
      rfl
    · exact hfix
    · rw [map_mul, AlgEquiv.mul_apply, hfix, hfix]
  obtain ⟨a, ha⟩ := BoundaryResidueAction.descent F L _ h₁
  exact hx a ha.symm

theorem regular_act (t : Torus L χ) (ht : t ∈ regularTorus F L χ hm) :
    act F L g χ hm t ∈ regularTorus F L χ hm := by
  rw [mem_regularTorus] at ht ⊢
  rw [act_val, res_sigma]
  intro a ha
  apply ht a
  exact (galoisResidueAction F L g).injective (ha.trans (BoundaryResidueAction.fixes_base F L g a).symm)

include hdeg hg in
theorem act_ne (t : Torus L χ) (ht : t ∈ regularTorus F L χ hm) :
    t ≠ act F L g χ hm t := by
  intro he'
  have h := nonscalar_moved F L m₀ g hdeg hg hm (ι t).val ((mem_regularTorus F L χ hm t).mp ht)
  rw [← act_val, ← he', sub_self] at h
  exact ((h.map τ).ne_zero (map_zero τ))

end
end GL3LLC.LocalUnram.EllipticCoord
