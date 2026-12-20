import GL3LLC.SelfTwist
import GL3LLC.ClassicalWeilFactors

/-!
# Self-twists of smooth Weil representations

For `prop:tame-base-self-twists`, reciprocity identifies all abstract self-twists
with continuous quasi-characters. The kernel of the representation lies in the
kernel of every self-twist, so smoothness follows from the same open subgroup.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory MonomialInduction

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (τ : FDRep ℂ (W F))

/-- Reciprocity as a homomorphism between character groups. -/
def liftHom : ContinuousQuasiChar F →* (W F →* ℂˣ) where
  toFun := lift F
  map_one' := lift_one F
  map_mul' := lift_mul F

/-- Self-twists realized by continuous characters of the field. -/
def selfTwists : Subgroup (ContinuousQuasiChar F) :=
  (SelfTwist.X τ).comap (liftHom F)

theorem mem_selfTwists (η : ContinuousQuasiChar F) :
    η ∈ selfTwists F τ ↔ Nonempty (τ ≅ twist τ (lift F η)) := Iff.rfl

/-- The original open kernel works simultaneously for all self-twists. -/
theorem smoothChar_selfTwist (hs : smooth F τ) (hpos : 0 < Module.finrank ℂ τ)
    (χ : W F →* ℂˣ) (hχ : χ ∈ SelfTwist.X τ) : smoothChar F χ := by
  letI : Nontrivial τ := Module.finrank_pos_iff.mp hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : τ)
  obtain ⟨i⟩ := (show Nonempty (τ ≅ twist τ χ) from hχ)
  obtain ⟨S, hS⟩ := hs
  refine ⟨S, fun g hg => ?_⟩
  have h := hS g hg
  have he : (twist τ χ).ρ g = 1 := by
    rw [FDRep.Iso.conj_ρ i, h]
    ext w
    exact (FDRep.isoToLinearEquiv i).apply_symm_apply w
  apply Units.ext
  apply smul_left_injective ℂ hv
  change (χ g : ℂ) • v = (1 : ℂ) • v
  rw [one_smul]
  have he' : (twist τ χ).ρ g v = v := by rw [he]; rfl
  rwa [twist_apply, h, Module.End.one_apply] at he'

/-- In positive rank all self-twists come from the field by reciprocity. -/
def selfTwistsEquivOfPos (hs : smooth F τ) (hpos : 0 < Module.finrank ℂ τ) :
    selfTwists F τ ≃* SelfTwist.X τ := by
  refine MulEquiv.ofBijective ((liftHom F).subgroupComap (SelfTwist.X τ)) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (lift_injective F (congrArg Subtype.val h))
  · rintro ⟨χ, hχ⟩
    obtain ⟨η, rfl⟩ := ((reciprocity F).2 χ).mp (smoothChar_selfTwist F τ hs hpos χ hχ)
    exact ⟨⟨η, hχ⟩, rfl⟩

def selfTwistsEquiv (hs : smooth F τ) (hd : Module.finrank ℂ τ = 3) :
    selfTwists F τ ≃* SelfTwist.X τ :=
  selfTwistsEquivOfPos F τ hs (by omega)

@[simp] theorem selfTwistsEquiv_apply (hs : smooth F τ) (hd : Module.finrank ℂ τ = 3)
    (η : selfTwists F τ) :
    (selfTwistsEquiv F τ hs hd η).val = lift F η.val := rfl

theorem card_selfTwists (hs : smooth F τ) (hd : Module.finrank ℂ τ = 3) :
    Nat.card (selfTwists F τ) = Nat.card (SelfTwist.X τ) :=
  Nat.card_congr (selfTwistsEquiv F τ hs hd).toEquiv

theorem selfTwist_cube (hd : Module.finrank ℂ τ = 3) (η : ContinuousQuasiChar F)
    (hη : η ∈ selfTwists F τ) : η ^ 3 = 1 := by
  have h := SelfTwist.pow_finrank τ (lift F η) ((mem_selfTwists F τ η).mp hη)
  rw [hd] at h
  apply lift_injective F
  change liftHom F (η ^ 3) = liftHom F 1
  rw [map_pow, map_one]
  exact h

/-- A self-twist still intertwines after applying any further twist. -/
theorem selfTwist_iso (η : ContinuousQuasiChar F) (hη : η ∈ selfTwists F τ)
    (ν : ContinuousQuasiChar F) :
    Nonempty (twist τ (lift F (η * ν)) ≅ twist τ (lift F ν)) := by
  obtain ⟨i⟩ := (mem_selfTwists F τ η).mp hη
  rw [lift_mul, ← twist_twist]
  apply Nonempty.map Iso.symm
  let L := FDRep.isoToLinearEquiv i
  refine ⟨Action.mkIso L.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change L.toLinearMap.comp ((lift F ν g : ℂ) • τ.ρ g) =
    ((lift F ν g : ℂ) • (twist τ (lift F η)).ρ g).comp L.toLinearMap
  ext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, FDRep.Iso.conj_ρ i,
    LinearEquiv.conj_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, L]

theorem epsilon_selfTwist (hs : smooth F τ) (η : ContinuousQuasiChar F)
    (hη : η ∈ selfTwists F τ) (ν : ContinuousQuasiChar F) (ψ : LocalAddCharData F) (s : ℂ) :
    epsilon F (twist τ (lift F (η * ν))) ψ s = epsilon F (twist τ (lift F ν)) ψ s := by
  obtain ⟨i⟩ := selfTwist_iso F τ η hη ν
  exact epsilon_iso F _ _ (smooth_twist F τ _ hs) (smooth_twist F τ _ hs) i ψ s

end

end GL3LLC.LocalWeil
