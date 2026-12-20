import GL3LLC.AutomorphicCharacterModel

/-!
# Transfer of an adapted character across nearby cubic embeddings

A change of the field subgroup inside a sufficiently deep unit layer
changes its character by the linear trace phase. The even plane subgroup
is unchanged because the two uniformizer powers have the same digit.
The trace pairing then identifies both the odd and the even formulas
on the common subgroup.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits
open IwahoriPlane IwahoriDigits

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem trace_diff_mem {r : ℤ} {B B' X : Mat F}
    (hB : InIwahoriPower F (1-r) (B'-B)) (hX : InIwahoriPower F r X) :
    (B' * X).trace - (B * X).trace ∈ lattice F 1 := by
  have ht := IwahoriTraceDual.trace_mem F (IwahoriTraceDual.mul_mem F hB hX)
  rwa [sub_mul, Matrix.trace_sub, show (1-r+r+2)/3 = 1 by omega] at ht

private theorem character_agree (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    {x y : F} (h : y-x ∈ lattice F 1) : ψ.character x = ψ.character y := by
  have ht := (ψ.trivialOnLattice_iff 1).mpr (by omega) _ h
  have he := ContinuousAddChar.map_add_eq_mul ψ.character (y-x) x
  rwa [sub_add_cancel, ht, one_mul, eq_comm] at he

private theorem quadratic_agree (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) {r : ℤ} (hr : 0 < r) {B B' X : Mat F}
    (hB : InIwahoriPower F (1-r) (B'-B)) (hX : InIwahoriPower F r X) :
    ψ.character ((B * X).trace - (B * X^2).trace / 2) =
      ψ.character ((B' * X).trace - (B' * X^2).trace / 2) := by
  have hsq : InIwahoriPower F r (X^2) := by
    rw [sq]
    exact inIwahoriPower_antitone F (by omega) (IwahoriTraceDual.mul_mem F hX hX)
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2' : (2 : F)⁻¹ ∈ lattice F 0 := by rw [mem_lattice, ord_inv, h2]; simp
  apply character_agree F ψ hψ
  rw [sub_sub_sub_comm, ← sub_div, div_eq_mul_inv]
  exact sub_mem_lattice F (trace_diff_mem F hB hX)
    (mul_mem_lattice F (trace_diff_mem F hB hsq) h2')

private theorem plane_agree {r : ℤ} (hr : 0 < r) {A A' : Mat F}
    (hA : InIwahoriPower F r A) (hA' : InIwahoriPower F r A')
    (h : InIwahoriPower F (r+1) (A'-A)) :
    K F r hr A hA = K F r hr A' hA' := by
  ext g
  rw [mem_K_iff_sub, mem_K_iff_sub]
  apply exists_congr
  intro x
  have hd := IwahoriTraceDual.mul_mem F h (diag_mem F x.val)
  rw [add_zero, sub_mul] at hd
  constructor
  · intro hg
    simpa only [sub_sub_sub_cancel_right] using IwahoriUnits.sub_mem F hg hd
  intro hg
  simpa only [sub_add_sub_cancel] using IwahoriUnits.add_mem F hg hd

variable (E E' : Type) [Field E] [Field E']
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  [Algebra F E'] [ValuativeExtension F E'] [Module.Finite F E']
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (hdeg' : Module.finrank F E' = 3) (hres' : residueDegree F E' = 1)
  (pi' : ringOfIntegers E') (hpi' : (ValuativeRel.valuation E').IsUniformizer (pi' : E'))

local notation "M₀" => emb F E hdeg hres pi hpi
local notation "M₁" => emb F E' hdeg' hres' pi' hpi'
local notation "g₀" => embUnit F E hdeg hres pi hpi
local notation "g₁" => embUnit F E' hdeg' hres' pi' hpi'

private theorem change_factors (I H : Subgroup (Group3 F)) (e : Eˣ ≃* E'ˣ)
    (hclose : ∀ x : Eˣ, (g₀ x)⁻¹ * g₁ (e x) ∈ H)
    (hfac : ∀ g ∈ I, ∃ (t : Eˣ) (k : Group3 F), k ∈ H ∧
      g.val = M₀ (t : E) * k.val) :
    ∀ g ∈ I, ∃ (t : E'ˣ) (k : Group3 F), k ∈ H ∧
      g.val = M₁ (t : E') * k.val := by
  intro g hg
  obtain ⟨t, k, hk, he⟩ := hfac g hg
  refine ⟨e t, ((g₀ t)⁻¹ * g₁ (e t))⁻¹ * k, H.mul_mem (H.inv_mem (hclose t)) hk, ?_⟩
  rw [← embUnit_val, ← Units.val_mul, ← mul_assoc, mul_inv_rev, inv_inv,
    mul_inv_cancel_left, Units.val_mul, embUnit_val]
  exact he

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (m : ℕ) (hm : 0 < m)
  (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (β' : E') (ξ : ContinuousQuasiChar E) (ξ' : ContinuousQuasiChar E')
  (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)
  (e : Eˣ ≃* E'ˣ)
  (hepi : e (Units.mk0 (pi : E) hpi.ne_zero) = Units.mk0 (pi' : E') hpi'.ne_zero)
  (hclose : ∀ x : Eˣ,
    (embUnit F E hdeg hres pi hpi x)⁻¹ * embUnit F E' hdeg' hres' pi' hpi' (e x) ∈
      U F ((m/2+1 : ℕ) : ℤ) (Int.natCast_pos.mpr (Nat.succ_pos _)))
  (hB : InIwahoriPower F (1 - (((m+1)/2 : ℕ) : ℤ))
    (emb F E' hdeg' hres' pi' hpi' β' - emb F E hdeg hres pi hpi β))
  (hphase : ∀ x : Eˣ, ξ' (e x) = ξ x *
    ψ.character (emb F E hdeg hres pi hpi β *
      (((embUnit F E hdeg hres pi hpi x)⁻¹ * embUnit F E' hdeg' hres' pi' hpi' (e x)).val - 1)).trace)

include hepi hclose in
/-- The digit condition defining the plane is unchanged when the two
uniformizers agree up to a positive relative layer. -/
theorem near_plane_eq (h : ℕ) (hh : 0 < h) :
    planeGroup F E hdeg hres pi hpi h hh =
      planeGroup F E' hdeg' hres' pi' hpi' h hh := by
  let t := (Units.mk0 (pi : E) hpi.ne_zero) ^ h
  have ht : (t : E) = (pi : E) ^ h := by simp only [t, Units.val_pow_eq_pow_val, Units.val_mk0]
  have ht' : (e t : E') = (pi' : E') ^ h := by
    dsimp only [t]
    rw [map_pow, hepi, Units.val_pow_eq_pow_val, Units.val_mk0]
  have hg : InIwahoriPower F (h : ℤ) (g₀ t).val := by
    rw [embUnit_val, ht]
    exact pow_mem F E hdeg hres pi hpi h
  have hd := (mem_U F 1 (by decide) _).mp
    (U_antitone F (by decide : (0:ℤ) < 1) _ (by omega) (hclose t))
  have hmul := IwahoriTraceDual.mul_mem F hg hd
  rw [mul_sub, mul_one, ← Units.val_mul, mul_inv_cancel_left, embUnit_val, embUnit_val,
    ht, ht'] at hmul
  exact plane_agree F (by omega : (0:ℤ) < h) _ _ hmul

include hψ hchar hm hβ htype hepi hclose hB hphase in
/-- The same subgroup and inducing character furnish the adapted model
for the second embedding. Only the input parameter needs a depth
hypothesis. The argument applies also to inseparable cubic fields. -/
theorem adapted_transfer :
    Adapted F E' hdeg' hres' pi' hpi' ψ m β' ξ' I χ := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨hg, hξ⟩ := htype.1 x
    obtain ⟨hU, hlin⟩ := deep_character F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
    let d := (g₀ x)⁻¹ * g₁ (e x)
    have hd : d ∈ I := hU (hclose x)
    have he : g₀ x * d = g₁ (e x) := mul_inv_cancel_left _ _
    have hy : g₁ (e x) ∈ I := he ▸ I.mul_mem hg hd
    refine ⟨hy, ?_⟩
    rw [show (⟨g₁ (e x), hy⟩ : I) = ⟨g₀ x, hg⟩ * ⟨d, hd⟩ from Subtype.ext he.symm,
      map_mul, hξ, hlin d (hclose x), hphase]
  · intro ho
    obtain ⟨hfac, hle, hlin⟩ := htype.2.1 ho
    refine ⟨change_factors F E E' hdeg hres pi hpi hdeg' hres' pi' hpi' I _ e hclose hfac,
      hle, ?_⟩
    intro u hu
    rw [hlin u hu]
    apply character_agree F ψ hψ
    apply trace_diff_mem F hB
    exact inIwahoriPower_antitone F (show (((m+1)/2 : ℕ) : ℤ) ≤ ((m/2+1 : ℕ) : ℤ) by omega) hu
  intro h hh he
  dsimp only
  rw [← near_plane_eq F E E' hdeg hres pi hpi hdeg' hres' pi' hpi' m e hepi hclose h hh]
  obtain ⟨hfac, hle, hquad⟩ := htype.2.2 h hh he
  have hd (x : Eˣ) : (g₀ x)⁻¹ * g₁ (e x) ∈ planeGroup F E hdeg hres pi hpi h hh := by
    apply U_le_K
    exact U_antitone F _ _ (by omega) (hclose x)
  refine ⟨change_factors F E E' hdeg hres pi hpi hdeg' hres' pi' hpi' I _ e hd hfac,
    hle, ?_⟩
  intro u hu
  rw [hquad u hu]
  apply quadratic_agree F ψ hψ hchar (show (0:ℤ) < h by omega)
  · rwa [show (h:ℤ) = (((m+1)/2 : ℕ) : ℤ) by omega]
  exact K_le_U F _ _ _ _ hu

end
end GL3LLC.AutomorphicCubic
