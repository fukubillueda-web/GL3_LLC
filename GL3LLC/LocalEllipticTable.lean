import GL3LLC.LocalEllipticAction
import GL3LLC.LocalEllipticSplit
import GL3LLC.LocalEllipticCosets
import Mathlib.RepresentationTheory.Character

/-!
# Regular elliptic conjugacy and the character table

The centralizer is the image of the actual unit quotient. The splitting
coordinates locate all three conjugates. A nonscalar root of the
characteristic polynomial and the cyclic basis give surjectivity onto
the regular elliptic locus. Only the character value on the embedded
torus is needed from finite representation theory.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.EllipticCoord
noncomputable section
open DVR Skew LocalWeil ArtinTraceCharacter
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

local notation "E₀" => regularMatrix F m₀ hm
local notation "R₀" => regularTorus F L χ hm
local notation "s₀" => act F L g χ hm

def embed : Torus L χ →* GM F m₀ := (D).embed.comp (ι).toMonoidHom

local notation "e₀" => embed F L g hdeg hres he hg χ hm

theorem embed_injective : Function.Injective e₀ :=
  (D).embed_injective.comp (ι).injective

theorem regular_embed (t : Torus L χ) (ht : t ∈ R₀) :
    irreducibleResidue k ((ρ).mapMatrix (e₀ t).val) := by
  letI : IsLocalHom τ := res_local L m₀ hm
  exact regular_of_torus D ρ (res_onto F m₀ hm) τ (res_base F L m₀ he hm) (ι t).val
    ((mem_regularTorus F L χ hm t).mp ht)

theorem regular_mem (a : GM F m₀) (t : Torus L χ) (ht : t ∈ R₀) :
    a * e₀ t * a⁻¹ ∈ E₀ := by
  apply (mem_regularMatrix F m₀ hm _).mpr
  exact conjugate_regular ρ (isConj_iff.mpr ⟨a, rfl⟩)
    (regular_embed F L g hdeg hres he hg χ hm t ht)

theorem centralizes (t : Torus L χ) (ht : t ∈ R₀)
    (x : GM F m₀) (hx : x * e₀ t = e₀ t * x) : ∃ b, e₀ b = x := by
  have hu := nonscalar_moved F L m₀ g hdeg hg hm (ι t).val
    ((mem_regularTorus F L χ hm t).mp ht)
  obtain ⟨b, hb⟩ := centralizer D (ι t) hu x hx
  exact ⟨(ι).symm b, by
    change (D).embed (ι ((ι).symm b)) = x
    rw [MulEquiv.apply_symm_apply,hb]⟩

theorem conjugate_torus (x : GM F m₀) (hx : x ∈ E₀) :
    ∃ t ∈ R₀, IsConj (e₀ t) x := by
  letI : Nontrivial (R F m₀) := (res_onto F m₀ hm).nontrivial
  letI : Nontrivial (R L m₀) := (res_onto L m₀ hm).nontrivial
  letI : IsLocalHom ρ := res_local F m₀ hm
  letI : IsLocalHom τ := res_local L m₀ hm
  letI := residueFieldFintype F
  letI := residueFieldFintype L
  have hf : Module.finrank k l = 3 := (residueDegree_eq_finrank_residueField F L).symm.trans hres
  obtain ⟨u,hu,hx'⟩ := regular_conjugate D ρ τ (res_onto L m₀ hm) (res_nilpotent L m₀ hm)
    (res_base F L m₀ he hm) hf (nonscalar_moved F L m₀ g hdeg hg hm)
    x ((mem_regularMatrix F m₀ hm x).mp hx)
  obtain ⟨t,rfl⟩ := (ι).surjective u
  exact ⟨t, (mem_regularTorus F L χ hm t).mpr hu, hx'⟩

theorem conjugate_act (t : Torus L χ) (ht : t ∈ R₀) :
    IsConj (e₀ t) (e₀ (s₀ t)) := by
  letI : Nontrivial (R F m₀) := (res_onto F m₀ hm).nontrivial
  letI : IsLocalHom ρ := res_local F m₀ hm
  exact conj_sigma D ρ (ι t) (ι (s₀ t)) (regular_embed F L g hdeg hres he hg χ hm t ht)
    (act_val F L g χ hm t)

include hdeg hg in
theorem act2_ne (t : Torus L χ) (ht : t ∈ R₀) : t ≠ s₀ (s₀ t) := by
  intro he'
  apply act_ne F L g hdeg hg χ hm t ht
  have hc : s₀ (s₀ (s₀ t)) = t := by
    apply (ι).injective
    apply Units.ext
    rw [act_val, act_val, act_val, cube₁ F L m₀ g hdeg]
  exact hc.symm.trans (congrArg s₀ he'.symm)

theorem conjugate_iff (t : Torus L χ) (ht : t ∈ R₀) (u : Torus L χ) :
    IsConj (e₀ t) (e₀ u) ↔ u = t ∨ u = s₀ t ∨ u = s₀ (s₀ t) := by
  constructor
  · intro h
    letI : IsLocalHom τ := res_local L m₀ hm
    rcases conj_spectrum D τ (ι t) (ι u) h with h'|h'|h'
    · exact Or.inl ((ι).injective (Units.ext h'))
    · exact Or.inr (Or.inl ((ι).injective (Units.ext (h'.trans (act_val F L g χ hm t).symm))))
    · right
      right
      apply (ι).injective
      apply Units.ext
      rw [act_val, act_val]
      exact h'
  · have h₁ := conjugate_act F L g hdeg hres he hg χ hm t ht
    rintro (rfl|rfl|rfl)
    · exact IsConj.refl _
    · exact h₁
    · exact h₁.trans (conjugate_act F L g hdeg hres he hg χ hm _ (regular_act F L g χ hm t ht))

variable (π : Fˣ) (hπ : ord F (π : F) = 1)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)
  (V : FDRep ℂ (GM F χ.conductor)) (θ : Torus L χ → ℂ)

local notation "P₀" => matrixPhase F m₀ π ψ 0
local notation "p₀" => torusPhase L χ (traceAddCharData F L ψ)
  (denominator F L he π hπ χ ψ hψ)

theorem embed_phase (t : Torus L χ) (_ht : t ∈ R₀) : P₀ (e₀ t) = p₀ t :=
  torus_phase F L g hdeg hres he hg χ π hπ ψ hψ hm t


set_option maxHeartbeats 400000 in
/-- Regular elliptic coordinates at any positive level. -/
def table (hval : values F L g hdeg hres he hg χ hm V.character θ) :
    RegularTable P₀ V.character p₀ θ E₀ R₀ := by
  refine assemble (G := GM F m₀) (T := Torus L χ) (P := P₀) (p := p₀) (E := E₀) (R := R₀)
    e₀ ?_ ?_ ?_ ?_ s₀ ?_ ?_ ?_ ?_ ?_ V.character θ ?_ ?_
  · intro a t ht
    exact regular_mem F L g hdeg hres he hg χ hm a t ht
  · intro t ht
    exact embed_phase F L g hdeg hres he hg χ hm π hπ ψ hψ t ht
  · intro t ht x hx
    exact centralizes F L g hdeg hres he hg χ hm t ht x hx
  · exact embed_injective F L g hdeg hres he hg χ hm
  · exact regular_act F L g χ hm
  · exact act_ne F L g hdeg hg χ hm
  · exact act2_ne F L g hdeg hg χ hm
  · exact conjugate_torus F L g hdeg hres he hg χ hm
  · exact conjugate_iff F L g hdeg hres he hg χ hm
  · exact V.char_conj
  · exact hval

end
end GL3LLC.LocalUnram.EllipticCoord
