import GL3LLC.SelfTwist
import GL3LLC.WeilRestrictionTwist
import GL3LLC.LocalWeilInertia

/-!
# Recovering induction from a self-twist

Translating one eigenvector of a self-twist operator by representatives of
the cosets of the character kernel gives distinct eigenvalues. When the
index equals the dimension, these translates give an eigenbasis. Its base
line carries the smooth character of the upper Weil group.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open CategoryTheory SelfTwist MonomialInduction

namespace MonomialInduction.Frame

variable {G H Y : Type} [Group G] [Group H] [Fintype Y] [MulAction G Y]
    (D : Frame G H Y) (V : FDRep ℂ G)

omit [Fintype Y] [MulAction G Y] in
/-- In an eigenbasis with distinct eigenvalues, every eigenvector for
the eigenvalue at a specified index is supported at that index. -/
private theorem eigenline (B : Module.End ℂ V) (b : Module.Basis Y ℂ V)
    (a : Y → ℂ) (ha : Function.Injective a) (hb : ∀ i, B (b i) = a i • b i)
    (x : Y) (v : V) (hv : B v = a x • v) : ∃ c : ℂ, v = c • b x := by
  classical
  have hcoord (i : Y) : (b.coord i).comp B = a i • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply]
    split
    · subst j
      rfl
    · rw [smul_zero, smul_zero]
  refine ⟨b.coord x v, b.ext_elem (fun i => ?_)⟩
  change b.coord i v = b.coord i (b.coord x v • b x)
  rw [map_smul, Module.Basis.coord_apply b i (b x), Module.Basis.repr_self_apply, smul_eq_mul]
  split
  · subst i
    rw [mul_one]
  · rename_i hne
    rw [mul_zero]
    have he := DFunLike.congr_fun (hcoord i) v
    rw [LinearMap.comp_apply, hv, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at he
    exact by_contra fun h => hne (ha (mul_right_cancel₀ h he))

/-- The character is injective on the chosen coset representatives. -/
private theorem distinct_values (μ : X V) (hker : μ.val.ker = D.i.range) :
    Function.Injective fun y => μ.val (D.s y) := by
  intro y z h
  have hmem : (D.s z)⁻¹ * D.s y ∈ D.i.range := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact h.symm
  have he := (D.stab _).mpr hmem
  rwa [mul_smul, D.hs, inv_smul_eq_iff, D.hs] at he

/-- The translates of an eigenvector are eigenvectors with rescaled eigenvalues. -/
private theorem translate (μ : X V) (a : ℂ) (v : V)
    (hv : (A V μ).HasEigenvector a v) (g : G) :
    (A V μ).HasEigenvector ((μ.val g : ℂ)⁻¹ * a) (V.ρ g v) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · have h := DFunLike.congr_fun (rho_mul_A V μ g) v
    rw [Module.End.mul_apply, hv.apply_eq_smul, map_smul, LinearMap.smul_apply,
      Module.End.mul_apply] at h
    rw [mul_smul]
    exact ((inv_smul_eq_iff₀ (μ.val g).ne_zero).mpr h).symm
  · intro hz
    have he := congrArg (V.ρ g⁻¹) hz
    rw [Representation.inv_self_apply, map_zero] at he
    exact hv.2 he

/-- A self-twist whose kernel has index equal to the dimension gives
an inducing character on the stabilizer and an explicit eigenline. -/
theorem induced_of_selfTwist [Nontrivial V] (hd : Fintype.card Y = Module.finrank ℂ V)
    (μ : X V) (hker : μ.val.ker = D.i.range) :
    ∃ (χ : H →* ℂˣ) (v : V), v ≠ 0 ∧
      (∀ h : H, V.ρ (D.i h) v = (χ h : ℂ) • v) ∧ Nonempty (V ≅ D.rep χ) := by
  obtain ⟨a, ha⟩ := (A V μ).exists_eigenvalue
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have ha0 : a ≠ 0 := by
    intro hz
    apply hv.2
    apply ((Module.End.isUnit_iff _).mp (isUnit_A V μ)).1
    rw [hv.apply_eq_smul, hz, zero_smul, map_zero]
  let c (y : Y) := (μ.val (D.s y) : ℂ)⁻¹ * a
  let w (y : Y) := V.ρ (D.s y) v
  have hc : Function.Injective c := by
    intro y z he
    apply distinct_values D V μ hker
    exact Units.ext (inv_injective (mul_right_cancel₀ ha0 he))
  have hw (y : Y) : (A V μ).HasEigenvector (c y) (w y) :=
    translate V μ a v hv (D.s y)
  have hlin := (A V μ).eigenvectors_linearIndependent' c hc w hw
  letI : Nonempty Y := ⟨D.x⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hlin hd
  have hb (y : Y) : b y = V.ρ (D.s y) v := by
    rw [show ⇑b = w from coe_basisOfLinearIndependentOfCardEqFinrank hlin hd]
  have hdiag (y : Y) : A V μ (b y) = c y • b y := by
    rw [hb]
    exact (hw y).apply_eq_smul
  have hscalar (h : H) : ∃ z : ℂ, V.ρ (D.i h) v = z • v := by
    have hμ : μ.val (D.i h) = 1 :=
      MonoidHom.mem_ker.mp (hker.symm ▸ (show D.i h ∈ D.i.range from ⟨h, rfl⟩))
    have he : A V μ (V.ρ (D.i h) v) = c D.x • V.ρ (D.i h) v := by
      rw [(translate V μ a v hv (D.i h)).apply_eq_smul, hμ]
      simp [c, D.hs0]
    obtain ⟨z, hz⟩ := eigenline V (A V μ) b c hc hdiag D.x _ he
    exact ⟨z, by rw [hz, hb, D.hs0, map_one, Module.End.one_apply]⟩
  choose d hd' using hscalar
  let χ : H →* ℂˣ := MonoidHom.toHomUnits
    { toFun := d
      map_one' := by
        apply smul_left_injective ℂ hv.2
        change d 1 • v = (1 : ℂ) • v
        rw [← hd', map_one, map_one, Module.End.one_apply, one_smul]
      map_mul' := by
        intro g h
        apply smul_left_injective ℂ hv.2
        change d (g*h) • v = (d g * d h) • v
        rw [← hd', map_mul, map_mul, Module.End.mul_apply, hd', map_smul, hd', smul_smul, mul_comm] }
  refine ⟨χ, v, hv.2, hd', Nonempty.map Iso.symm ?_⟩
  let e := (D.basis χ).equiv b (Equiv.refl Y)
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change e.toLinearMap.comp ((D.rep χ).ρ g) = (V.ρ g).comp e.toLinearMap
  apply (D.basis χ).ext
  intro y
  have he (z : Y) : e (D.basis χ z) = b z := Module.Basis.equiv_apply _ _ _ _
  have hχ (h : H) : V.ρ (D.i h) v = (χ h : ℂ) • v := hd' h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, D.rep_basis,
    map_smul, he, he, hb, hb, ← Module.End.mul_apply, ← map_mul,
    ← D.s_mul_i_cocycle, map_mul, Module.End.mul_apply, hχ, map_smul]

end MonomialInduction.Frame

namespace LocalWeil

open CubicNormalOverfield CubicEmbeddingRepresentation
open scoped Classical CubicNormalOverfield

variable (T M : Type) [Field T] [Field M]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra T M] [ValuativeExtension T M] [Module.Finite T M] [IsGalois T M]

/-- For a cubic Weil representation a self-twist cutting out the cubic
extension realizes the representation as induction of a quasi-character. -/
theorem induced_of_selfTwist (hdeg : Module.finrank T M = 3)
    (τ : FDRep ℂ (W T)) (hs : smooth T τ) (hi : Irreducible T τ)
    (hd : Module.finrank ℂ τ = 3) (μ : X τ) (hker : μ.val.ker = (inclusion T M).range) :
    ∃ ξ : ContinuousQuasiChar M, Nonempty (τ ≅ induced T M ξ) := by
  letI : Nontrivial τ := Module.nontrivial_of_finrank_pos hi.2
  have hcard : Fintype.card (Points T M) = Module.finrank ℂ τ :=
    (card_embeddings_eq_finrank T M (overfield T M)).trans (hdeg.trans hd.symm)
  obtain ⟨χ, v, hv, hχ, he⟩ := (frame T M).induced_of_selfTwist τ hcard μ hker
  have hsm : smoothChar M χ := by
    obtain ⟨S, hS⟩ := smooth_restrict T M τ hs
    refine ⟨S, fun h hh => Units.ext ?_⟩
    apply smul_left_injective ℂ hv
    change (χ h : ℂ) • v = (1 : ℂ) • v
    rw [← hχ, one_smul]
    exact DFunLike.congr_fun (hS h hh) v
  obtain ⟨ξ, hξ⟩ := ((reciprocity M).2 χ).mp hsm
  refine ⟨ξ, ?_⟩
  rwa [induced, hξ]

end LocalWeil
end GL3LLC
