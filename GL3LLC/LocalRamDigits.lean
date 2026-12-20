import GL3LLC.LocalRamWeil
import GL3LLC.IwahoriPlaneField
import GL3LLC.VectorIntertwining
import GL3LLC.IwahoriPlaneNormal

/-!
# Graded conjugacy classes in the middle Iwahori quotient

Use the first two coordinates as representatives of triples modulo
the diagonal line. Rotation minus identity is invertible on this
quotient when the residue characteristic is different from three.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam

open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open CubicInductionConstant EpsilonPower AutomorphicCubic CubicIwahoriBasis
open IwahoriUnits Section17IwahoriPowers GodementJacquet IwahoriTopology
open Section17Supercuspidal VectorInduction RankThree CubicStationaryArithmetic
open scoped Classical

noncomputable section

open IwahoriGradedTrace IwahoriDigits IwahoriPlane IwahoriCosets CubicResidueData

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  {hdeg : Module.finrank F E = 3} {hres : residueDegree F E = 1}
  {pi : ringOfIntegers E} {hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)}
  {ψ : LocalAddCharData F} {m : ℕ} {β : E} {ξ : ContinuousQuasiChar E}
  {h : ℕ} (hh : 0 < h)

local notation "B₀" => emb F E hdeg hres pi hpi
local notation "j₀" => embUnit F E hdeg hres pi hpi
local notation "A₀" => B₀ ((pi:E)^h)
local notation "hA₀" => pow_mem F E hdeg hres pi hpi h
local notation "U₀" => U F (h:ℤ) (Nat.cast_pos.mpr hh)
local notation "U₁" => U F ((h:ℤ)+1) (Int.add_pos_of_nonneg_of_pos (Int.natCast_nonneg h) one_pos)
local notation "K₀" => ResidueField F
local notation "R₀" => RingEquiv.symm (commonResidue F E hdeg hres)
local notation "y₀" => digitUnit E pi hpi h hh

def vec {k : Type} [Zero k] (a : k × k) : Fin 3 → k := ![a.1,a.2,0]

theorem vec_injective {k : Type} [Zero k] : Function.Injective (@vec k _) := by
  intro a b hab
  exact Prod.ext (congrFun hab 0) (congrFun hab 1)

theorem rotate_const {k : Type} [Field k] (hm : ¬ 3 ∣ m)
    (x : Fin 3 → k) (hx : x = x ∘ rotate m) : ∀ i, x i = x 2 := by
  have h₀ := congrFun hx 0
  have h₁ := congrFun hx 1
  rcases show m % 3 = 1 ∨ m % 3 = 2 by omega with h|h <;>
    simp [rotate,h] at h₀ h₁ <;> intro i <;> fin_cases i <;> first | rfl | exact h₀ | exact h₁ | exact h₀.trans h₁ | exact h₁.trans h₀

/-- The diagonal line intersects the image of 1-rotation trivially. -/
theorem rotate_diff {k : Type} [Field k] (h3 : (3:k) ≠ 0) (hm : ¬ 3 ∣ m)
    (x : Fin 3 → k) (t : k) (hx : ∀ i, x i - x (rotate m i) = t) :
    t = 0 ∧ ∀ i, x i = x 2 := by
  have ht : t = 0 := by
    apply (mul_eq_zero.mp (show (3:k)*t = 0 from ?_)).resolve_left h3
    have a := hx 0
    have b := hx 1
    have c := hx 2
    rcases show m % 3 = 1 ∨ m % 3 = 2 by omega with h|h <;>
      simp [rotate,h] at a b c <;> linear_combination -a-b-c
  exact ⟨ht,rotate_const hm x (funext fun i => sub_eq_zero.mp ((hx i).trans ht))⟩

def orbitDigit (m : ℕ) {k : Type} [Field k] (t : k) (v : k × k) : Fin 3 → k :=
  vec v + (fun _ => t) + -(vec v ∘ rotate m)

theorem orbitDigit_injective {k : Type} [Field k] (h3 : (3:k) ≠ 0) (hm : ¬ 3 ∣ m)
    {s t : k} {v w : k × k} (he : orbitDigit m s v = orbitDigit m t w) :
    s = t ∧ v = w := by
  have hx (i : Fin 3) : (vec v - vec w) i - (vec v - vec w) (rotate m i) = t-s := by
    have hh := congrFun he i
    simp only [orbitDigit,Pi.add_apply,Pi.neg_apply,Function.comp_apply] at hh
    rw [Pi.sub_apply,Pi.sub_apply]
    linear_combination hh
  obtain ⟨ht,hu⟩ := rotate_diff h3 hm _ _ hx
  refine ⟨(sub_eq_zero.mp ht).symm,vec_injective ?_⟩
  funext i
  apply sub_eq_zero.mp
  exact (hu i).trans (sub_self (0:k))

def HasDigit (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi:E))
    (h : ℕ) (g : Group3 F) (v : Fin 3 → ResidueField F) : Prop :=
  InIwahoriPower F ((h:ℤ)+1) (g.val-1-
    emb F E hdeg hres pi hpi ((pi:E)^h) * diag F v)

def representative (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi:E))
    (h : ℕ) (hh : 0 < h) (v : Fin 3 → ResidueField F) : Group3 F :=
  IwahoriCosets.rep F (h:ℤ) (Nat.cast_pos.mpr hh) (emb F E hdeg hres pi hpi ((pi:E)^h))
    (pow_mem F E hdeg hres pi hpi h) v

local notation "digit" => HasDigit (F:=F) (E:=E) hdeg hres pi hpi h
local notation "rep₀" => representative (F:=F) (E:=E) hdeg hres pi hpi h hh

set_option maxHeartbeats 300000

theorem hasDigit_iff {g : Group3 F} {v : Fin 3 → ResidueField F} : digit g v ↔ (rep₀ v)⁻¹ * g ∈ U₁ :=
  (rep_inv_mul_mem_iff F (h:ℤ) (Nat.cast_pos.mpr hh) A₀ hA₀ v g).symm

theorem hasDigit_rep (v : Fin 3 → K₀) : digit (rep₀ v) v := by rw [hasDigit_iff hh]; simp

include hh in
theorem HasDigit.mem {g : Group3 F} {v : Fin 3 → ResidueField F}
    (hg : digit g v) : g ∈ U₀ := by
  have hu := U_antitone F (show 0 < (h:ℤ) by omega) (show 0 < (h:ℤ)+1 by omega)
    (by omega) ((hasDigit_iff hh).mp hg)
  have hr : rep₀ v ∈ U₀ := IwahoriCosets.rep_mem F (h:ℤ) (Nat.cast_pos.mpr hh) A₀ hA₀ v
  simpa only [mul_inv_cancel_left] using (U₀).mul_mem hr hu

theorem unique_digit (g : Group3 F) (hg : g ∈ U₀) : ∃! v, digit g v := by
  have ho : ord E ((pi:E)^h) = ((h:ℤ):WithTop ℤ) := by
    rw [ord_pow,ord_uniformizer E hpi]
    simp
  exact exists_unique_emb_digit F E hdeg hres pi hpi _ ho (g.val-1) hg

include hh

theorem HasDigit.mul {g k : Group3 F} {v w : Fin 3 → ResidueField F}
    (hg : digit g v) (hk : digit k w) : digit (g*k) (v+w) :=
  (hasDigit_iff hh).mpr (mul_digit F (h:ℤ) (Nat.cast_pos.mpr hh) A₀ hA₀ (x:=v) (y:=w) (g:=g) (k:=k)
    ((hasDigit_iff hh).mp hg) ((hasDigit_iff hh).mp hk))

theorem HasDigit.inv {g : Group3 F} {v : Fin 3 → ResidueField F}
    (hg : digit g v) : digit g⁻¹ (-v) := by
  obtain ⟨x,hx,_⟩ := unique_digit (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi)
    hh g⁻¹ ((U₀).inv_mem (hg.mem hh))
  have h1 := hg.mul hh hx
  rw [mul_inv_cancel] at h1
  have h0 : digit 1 0 := by unfold HasDigit; simp [InIwahoriPower]
  have he := (unique_digit hh _ ((U₀).one_mem)).unique h1 h0
  rwa [←eq_neg_of_add_eq_zero_right he]

theorem HasDigit.congr {g k : Group3 F} {v w : Fin 3 → ResidueField F}
    (hg : digit g v) (hk : digit k w) :
    g⁻¹*k ∈ U₁ ↔ v=w := by
  constructor
  · intro hmul
    have hv : digit k v := by
      apply (hasDigit_iff hh).mpr
      simpa only [mul_assoc,mul_inv_cancel_left] using
        (U₁).mul_mem ((hasDigit_iff hh).mp hg) hmul
    exact (unique_digit hh _ (hk.mem hh)).unique hv hk
  · rintro rfl
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      (U₁).mul_mem ((U₁).inv_mem ((hasDigit_iff hh).mp hg)) ((hasDigit_iff hh).mp hk)

omit hh in
theorem HasDigit.conjugate {g : Group3 F} {v : Fin 3 → ResidueField F}
    (hg : digit g v) (x : Eˣ)
    (ho : ord E (x:E) = ((-(m:ℤ)):WithTop ℤ)) :
    digit (j₀ x * g * (j₀ x)⁻¹) (v ∘ rotate m) := by
  let T := j₀ x
  let A := A₀
  have hT : InIwahoriPower F (-(m:ℤ)) T.val := (embUnit_depth F E hdeg hres pi hpi m x ho).1
  have hi : InIwahoriPower F (m:ℤ) (T⁻¹).val := (embUnit_depth F E hdeg hres pi hpi m x ho).2.1
  have hy := IwahoriTraceDual.mul_mem F hT (move_diag F m v hi)
  rw [show -(m:ℤ)+((m:ℤ)+1) = 1 by omega, mul_sub,←mul_assoc,←mul_assoc,
    Units.mul_inv,one_mul] at hy
  have hcomm : A * T.val = T.val * A := by
    unfold T A
    rw [embUnit_val,←map_mul,←map_mul,mul_comm]
  have h₁ := embUnit_conj_layer F E hdeg hres pi hpi x _ _ hg
  have h₂ := IwahoriTraceDual.mul_mem F hA₀ hy
  have hsum := IwahoriUnits.add_mem F h₁ h₂
  change InIwahoriPower F ((h:ℤ)+1)
    (T.val * (g.val-1-A*diag F v) * (T⁻¹).val +
      A*(T.val * diag F v * (T⁻¹).val - diag F (v ∘ rotate m))) at hsum
  rw [mul_sub,sub_mul,mul_sub A,←mul_assoc A,←mul_assoc A,hcomm,mul_assoc T.val A,
    sub_add_sub_cancel,mul_sub,mul_one,sub_mul,Units.mul_inv] at hsum
  exact hsum

theorem field_digit (y : ResidueField E) :
    digit (j₀ (y₀ y)) (fun _ => R₀ y) := by
  have hsub := emb_sub_scalar F E hdeg hres pi hpi (teichmuller E y)
  dsimp only at hsub
  rw [residueMap_teichmuller,Matrix.algebraMap_eq_diagonal] at hsub
  have hprod := IwahoriTraceDual.mul_mem F hA₀ hsub
  unfold HasDigit
  rw [embUnit_val,digitUnit_val,map_add,map_one,add_sub_cancel_left,map_mul]
  rw [mul_sub] at hprod
  exact hprod

omit hh in
theorem three_ne (ht : ¬ residueCharacteristic F ∣ 3) : (3:K₀) ≠ 0 := by
  rw [←Nat.cast_three,ne_eq,ringChar.spec]
  exact ht

omit hh in
theorem orbit_bijective (ht : ¬ residueCharacteristic F ∣ 3) (hp : ¬ 3 ∣ m) :
    Function.Bijective (fun u : ResidueField E × (K₀ × K₀) => orbitDigit m (R₀ u.1) u.2) := by
  letI := residueFieldFintype F
  letI := residueFieldFintype E
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    obtain ⟨he,hv⟩ := orbitDigit_injective (three_ne ht) hp h
    exact Prod.ext ((R₀).injective he) hv
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      ← Fintype.card_congr (R₀).toEquiv.symm]
    ring

end

end GL3LLC.LocalRam
