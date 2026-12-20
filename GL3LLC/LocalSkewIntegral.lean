import GL3LLC.LocalSkewFrame
import GL3LLC.BoundaryTraceResidue

/-!
# An integral conjugating matrix

A nonidentity automorphism of the unramified extension acts nontrivially
on the residue field. Lift a residue class moved by the automorphism.
The three pairwise differences of its conjugates are units. The associated
Vandermonde matrix is already invertible over the ring of integers.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Skew

noncomputable section
open DVR
open scoped Matrix Classical

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (M : ℕ) (g : L ≃ₐ[F] L) (hdeg : Module.finrank F L = 3)
  (hres : residueDegree F L = 3) (he : ramificationIndex F L = 1) (hg : g ≠ 1)

local notation "O" => ringOfIntegers
local notation "ι" => algebraMap (ringOfIntegers F) (ringOfIntegers L)
local notation "σ₀" => galoisIntegerEquiv F L g
local notation "σ₁" => sigma F L M g


omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L] in
include hdeg in
theorem order : g^3 = 1 := by
  have h : Nat.card (L ≃ₐ[F] L) = 3 := (IsGalois.card_aut_eq_finrank F L).trans hdeg
  rw [← h]
  exact pow_card_eq_one'

include hdeg hg in
theorem enum : (Finset.univ : Finset (L ≃ₐ[F] L)) = {1,g,g*g} := by
  have hc : Nat.card (L ≃ₐ[F] L) = 3 := (IsGalois.card_aut_eq_finrank F L).trans hdeg
  have h2 : g*g ≠ 1 := by
    intro h
    have h3 := order F L g hdeg
    rw [pow_succ,pow_two,h,one_mul] at h3
    contradiction
  have h1 : g ≠ g*g := fun e => hg (mul_left_cancel (e.symm.trans (mul_one _).symm))
  symm
  apply Finset.eq_univ_of_card
  rw [← Nat.card_eq_fintype_card, hc]
  simp [hg.symm,h2.symm,h1]

include hdeg in
theorem cube₀ (a : O L) : σ₀ (σ₀ (σ₀ a)) = a := by
  apply Subtype.ext
  change (g^3) (a:L) = (a:L)
  rw [order F L g hdeg]
  rfl

include hdeg hres hg in
theorem moved : ∃ a : O L, IsUnit (σ₀ a - a) := by
  letI : Algebra (ResidueField F) (ResidueField L) := (extensionResidueMap F L).toAlgebra
  let e := BoundaryResidueAction.action F L
  have hf : Function.Bijective e := (Nat.bijective_iff_surjective_and_card e).mpr
    ⟨BoundaryResidueAction.action_surjective F L,by
      rw [IsGalois.card_aut_eq_finrank,hdeg,BoundaryTraceResidue.residue_card F L,hres]⟩
  by_contra! h
  apply hg
  apply hf.injective
  ext x
  obtain ⟨a,rfl⟩ := residueMap_surjective L x
  rw [map_one]
  change residueMap L (σ₀ a) = residueMap L a
  by_contra hn
  apply h a
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  change residueMap L (σ₀ a - a) ≠ 0
  rw [map_sub]
  exact sub_ne_zero.mpr hn

def vand {S : Type} [CommRing S] (σ : S ≃+* S) (a : S) : Matrix3 S :=
  !![1,a,a^2; 1,σ a,(σ a)^2; 1,σ (σ a),(σ (σ a))^2]

theorem vand_unit {S : Type} [CommRing S] (σ : S ≃+* S) (a : S)
    (h3 : σ (σ (σ a)) = a) (h : IsUnit (σ a - a)) : IsUnit (vand σ a) := by
  have h₁ : IsUnit (σ (σ a) - σ a) := by simpa only [map_sub] using h.map σ
  have h₂ : IsUnit (a - σ (σ a)) := by simpa only [map_sub,h3] using h₁.map σ
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hd : (vand σ a).det = (σ a - a) * (σ (σ a) - σ a) * (σ (σ a) - a) := by
    simp [vand, Matrix.det_fin_three]
    ring
  rw [hd, ← neg_sub a (σ (σ a))]
  exact (h.mul h₁).mul h₂.neg

theorem vand_rows {S : Type} [CommRing S] (σ : S ≃+* S) (a : S)
    (h3 : σ (σ (σ a)) = a) :
    σ.toRingHom.mapMatrix (vand σ a) = cycle S * vand σ a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vand,cycle,Matrix.mul_apply,Fin.sum_univ_succ,h3]

include hdeg hg in
theorem descent (x : O L) (h : σ₀ x = x) : ∃ a, ι a = x := by
  have hf (s : L ≃ₐ[F] L) : s (x:L) = (x:L) := by
    have hs := Finset.mem_univ s
    rw [enum F L g hdeg hg] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have hh : g (x:L) = (x:L) := congrArg Subtype.val h
    rcases hs with rfl|rfl|rfl
    · rfl
    · exact hh
    · rw [AlgEquiv.mul_apply,hh,hh]
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  have hu : a ∈ O F := by
    apply (Valuation.HasExtension.val_map_le_one_iff (ValuativeRel.valuation F)
      (ValuativeRel.valuation L) a).mp
    rw [ha]
    exact x.property
  exact ⟨⟨a,hu⟩,Subtype.ext ha⟩

def primitive := (moved F L g hdeg hres hg).choose

def integral : Frame (O F) (O L) where
  i := ι
  inj := by
    intro x y h
    exact Subtype.ext ((algebraMap F L).injective (congrArg Subtype.val h))
  σ := σ₀
  cube := cube₀ F L g hdeg
  fixed a := Subtype.ext (g.commutes (a:F))
  desc := descent F L g hdeg hg
  V := (vand_unit σ₀ _ (cube₀ F L g hdeg _) (moved F L g hdeg hres hg).choose_spec).unit
  rows := vand_rows σ₀ _ (cube₀ F L g hdeg _)

end
end GL3LLC.LocalUnram.Skew

