import GL3LLC.LocalRamDigits
import GL3LLC.LocalRamTrace

/-!
# The Heisenberg trace in residue characteristic prime to three

A nonzero character on the middle layer is supported on the scalar
digit, by the commutator pairing and trace duality. This supplies an
orthogonal basis of the endomorphism algebra. Conjugation permutes
the basis lines, fixing only the identity. The resulting trace one,
together with the determinant normalization, fixes the sign.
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


local notation "digit" => HasDigit (F:=F) (E:=E) hdeg hres pi hpi h
local notation "rep₀" => representative (F:=F) (E:=E) hdeg hres pi hpi h hh

private theorem commutator_error (g k : Group3 F) (hg : g ∈ U₀) (hk : k ∈ U₀) :
    let X := g.val-1
    let Y := k.val-1
    let C := (k*g*(g*k)⁻¹).val-1
    InIwahoriPower F ((h:ℤ)+h) C ∧
    InIwahoriPower F ((h:ℤ)+h+h) (C - (Y*X-X*Y)) := by
  intro X Y C
  have hX : InIwahoriPower F (h:ℤ) X := hg
  have hY : InIwahoriPower F (h:ℤ) Y := hk
  have hi : InIwahoriPower F (h:ℤ) (((g*k)⁻¹).val-1) :=
    (U₀).inv_mem ((U₀).mul_mem hg hk)
  have hc := IwahoriUnits.sub_mem F (IwahoriTraceDual.mul_mem F hY hX)
    (IwahoriTraceDual.mul_mem F hX hY)
  have he : C - (Y*X-X*Y) = (Y*X-X*Y)*(((g*k)⁻¹).val-1) := by
    rw [mul_sub (Y*X-X*Y),mul_one]
    congr 1
    rw [show Y*X-X*Y = (k*g).val - (g*k).val by
      rw [Units.val_mul,Units.val_mul]; unfold X Y; noncomm_ring,sub_mul,Units.mul_inv]
    rfl
  have hr : InIwahoriPower F ((h:ℤ)+h+h) (C-(Y*X-X*Y)) := by
    rw [he]; exact IwahoriTraceDual.mul_mem F hc hi
  refine ⟨?_,hr⟩
  simpa only [sub_add_cancel] using IwahoriUnits.add_mem F
    (inIwahoriPower_antitone F (show (h:ℤ)+h ≤ (h:ℤ)+h+h by omega) hr) hc

namespace Model

variable (D : Model (F:=F) (E:=E) hdeg hres pi hpi ψ m β ξ)
  (hm : m = 2*h) (hp : ¬ 3 ∣ m) (hψ : ψ.conductor = -1)
  (hβ : ord E β = ((-(m:ℤ)):WithTop ℤ))

private theorem deep_action (a : D.J) (ha : a.val ∈ U₁) (hlevel : m = 2*h) :
    D.Λ a = (ψ.character (B₀ β * (a.val.val-1)).trace : ℂ) • (1 : Module.End ℂ D.V) := by
  exact D.character a.val (U_antitone F _ (show 0 < (h:ℤ)+1 by omega) (by omega) ha)

include hh hm hψ hβ in
set_option maxHeartbeats 600000 in
private theorem commutes (g : D.J) (hg : g.val ∈ U₀)
    (ht : LinearMap.trace ℂ D.V (D.Λ g) ≠ 0) :
    InIwahoriPower F (1-(h:ℤ)) ((g.val.val-1)*B₀ β - B₀ β*(g.val.val-1)) := by
  apply (IwahoriTraceDual.trace_dual F ψ hψ (h:ℤ) _).mp
  intro Y hY
  let k : D.J := ⟨oneAdd F (h:ℤ) (by omega) Y hY,
    D.middle h hh hm (oneAdd_mem F (h:ℤ) (by omega) Y hY)⟩
  have hk : k.val ∈ U₀ := oneAdd_mem F (h:ℤ) (by omega) Y hY
  have hy : k.val.val-1 = Y := add_sub_cancel_left _ _
  let a := k*g*(g*k)⁻¹
  let X := g.val.val-1
  let C := a.val.val-1
  have hcomm := commutator_error hh g.val k.val hg hk
  dsimp only at hcomm
  rw [hy] at hcomm
  have ha : a.val ∈ U₁ :=
    inIwahoriPower_antitone F (show (h:ℤ)+1 ≤ (h:ℤ)+h by omega) hcomm.1
  have hc : ψ.character (B₀ β*C).trace = 1 := by
    have htr : LinearMap.trace ℂ D.V (D.Λ (a*g)) = LinearMap.trace ℂ D.V (D.Λ g) := by
      rw [show a*g = k*g*k⁻¹ by unfold a; group]
      exact D.Λ.char_conj g k
    rw [map_mul,D.deep_action a ha hm,smul_mul_assoc,one_mul,map_smul,smul_eq_mul] at htr
    exact Units.ext (mul_right_cancel₀ ht (htr.trans (one_mul _).symm))
  have hb : InIwahoriPower F (-(m:ℤ)) (B₀ β) := by rw [emb_mem_iff,mem_lattice,hβ];simp
  have herr : ψ.character (B₀ β*(C-(Y*X-X*Y))).trace = 1 := by
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    have he : InIwahoriPower F ((h:ℤ)+h+h) (C-(Y*X-X*Y)) := hcomm.2
    exact lattice_antitone F (by omega) (IwahoriTraceDual.trace_mem F
      (IwahoriTraceDual.mul_mem F hb he))
  have he : (B₀ β*(Y*X-X*Y)).trace = (Y*(X*B₀ β-B₀ β*X)).trace := by
    rw [mul_sub (B₀ β),mul_sub Y (X*B₀ β),Matrix.trace_sub,Matrix.trace_sub,
        Matrix.trace_mul_comm (B₀ β) (Y*X),mul_assoc,
        ←mul_assoc (B₀ β) X Y,Matrix.trace_mul_comm (B₀ β * X)]
  rw [mul_sub (B₀ β),Matrix.trace_sub,he] at herr
  rw [←hc,←sub_add_cancel (B₀ β*C).trace (Y*(X*B₀ β-B₀ β*X)).trace,
    ContinuousAddChar.map_add_eq_mul,herr,one_mul]

include hh hm hp hψ hβ in
private theorem trace_support (g : D.J) (v : Fin 3 → K₀) (hg : digit g.val v)
    (ht : LinearMap.trace ℂ D.V (D.Λ g) ≠ 0) : ∀ i, v i = v 2 := by
  let z := Units.mk0 β ((ord_ne_top_iff E).mp (by rw [hβ];simp))
  have hz : ord E (z:E) = ((-(m:ℤ)):WithTop ℤ) := hβ
  let T := j₀ z
  have hT : T.val = B₀ β := rfl
  have hi := (embUnit_depth F E hdeg hres pi hpi m z hz).2.1
  have hc := D.commutes hh hm hψ hβ g (hg.mem hh) ht
  rw [←hT,show (g.val.val-1)*T.val-T.val*(g.val.val-1) =
    g.val.val*T.val-T.val*g.val.val by noncomm_ring] at hc
  have hx := IwahoriTraceDual.mul_mem F hc hi
  change InIwahoriPower F (1-(h:ℤ)+m) ((g.val.val*T.val-T.val*g.val.val)*(T⁻¹).val) at hx
  rw [show 1-(h:ℤ)+m = (h:ℤ)+1 by omega, sub_mul, mul_assoc, Units.mul_inv, mul_one] at hx
  have hr := hg.conjugate z hz
  apply rotate_const hp
  exact ((hr.congr hh hg).mp ((inv_mul_mem_iff F (h:ℤ) _ (hr.mem hh) _).mpr hx)).symm

def transv (v : K₀ × K₀) : D.J :=
  ⟨rep₀ (vec v),D.middle h hh hm (hasDigit_rep (hdeg:=hdeg) (hres:=hres) (pi:=pi)
    (hpi:=hpi) hh (vec v) |>.mem hh)⟩

theorem transv_digit (v : K₀ × K₀) : digit (D.transv hh hm v).val (vec v) :=
  hasDigit_rep hh (vec v)

include hp hψ hβ in
private theorem orthogonal (v w : K₀ × K₀) :
    LinearMap.trace ℂ D.V (D.Λ (D.transv hh hm v)⁻¹ * D.Λ (D.transv hh hm w)) =
      if w=v then (Module.finrank ℂ D.V:ℂ) else 0 := by
  rw [←map_mul]
  split
  · next e => rw [e,inv_mul_cancel,map_one,LinearMap.trace_one]
  · next ne =>
    by_contra ht
    have hx := (D.transv_digit hh hm v).inv hh |>.mul hh (D.transv_digit hh hm w)
    have hfix := D.trace_support hh hm hp hψ hβ ((D.transv hh hm v)⁻¹ * D.transv hh hm w)
      (-vec v + vec w) hx ht
    apply ne
    apply vec_injective
    funext i
    have he := hfix i
    change -(vec v i)+vec w i = -(0:K₀)+0 at he
    rw [neg_zero,add_zero,neg_add_eq_zero] at he
    exact he.symm

include hp hψ hβ in
private theorem independent :
    LinearIndependent ℂ (fun v => D.Λ (D.transv hh hm v)) := by
  letI := residueFieldFintype F
  rw [Fintype.linearIndependent_iff]
  intro f hf v
  have htr := congrArg (fun T => LinearMap.trace ℂ D.V (D.Λ (D.transv hh hm v)⁻¹*T)) hf
  rw [Finset.mul_sum,map_sum,mul_zero,map_zero] at htr
  simp_rw [mul_smul_comm,map_smul,smul_eq_mul,D.orthogonal hh hm hp hψ hβ] at htr
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at htr
  exact (mul_eq_zero.mp htr).resolve_right
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℂ) (M:=D.V)).ne')

theorem digit_unit_order (y : ResidueField E) :
    unitOrder E (y₀ y) = 0 := by
  apply WithTop.coe_injective
  rw [←ord_coe_eq_unitOrder,(mem_unitGroup_iff_ord_eq_zero E _).mp
    (unitFiltration_le_unitGroup E _ (digitUnit_mem E pi hpi h hh y))]
  simp

/-- The two-coordinate model keeps the zero vector as the identity line. -/
private theorem transv_zero : D.transv hh hm 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change 1 + A₀ * diag F (vec 0) = 1
  have he : vec (0 : K₀ × K₀) = 0 := by funext i; fin_cases i <;> rfl
  rw [he,diag_zero,mul_zero,add_zero]

private theorem torus_line (z : Eˣ) (hz : ord E (z:E) = ((-(m:ℤ)):WithTop ℤ))
    (v : K₀ × K₀) :
    let r := vec v ∘ rotate m
    let w := (r 0-r 2, r 1-r 2)
    ∃ c : ℂ, (Representation.linHom D.Λ D.Λ) (D.torus z) (D.Λ (D.transv hh hm v)) =
      c • D.Λ (D.transv hh hm w) := by
  intro r w
  let y := commonResidue F E hdeg hres (r 2)
  let u := D.transv hh hm w
  let b := D.torus (y₀ y)
  let g := D.torus z * D.transv hh hm v * (D.torus z)⁻¹
  have hact : (Representation.linHom D.Λ D.Λ) (D.torus z) (D.Λ (D.transv hh hm v)) =
      D.Λ g := by unfold g; rw [map_mul,map_mul];rfl
  have hg : digit g.val r := (D.transv_digit hh hm v).conjugate z hz
  have hb : digit b.val (fun _ => R₀ y) := field_digit hh y
  have hh' : vec w + (fun _ => R₀ y) = r := by
    rw [show R₀ y = r 2 from (commonResidue F E hdeg hres).symm_apply_apply _]
    funext i
    fin_cases i <;> simp [vec,w]
  let a := (u*b)⁻¹*g
  have ha : a.val ∈ U₁ := (((D.transv_digit hh hm w).mul hh hb).congr hh hg).mpr hh'
  have hs : D.Λ b = (ξ (y₀ y) : ℂ) • (1 : Module.End ℂ D.V) :=
    D.scalar _ (Or.inr (by rw [digit_unit_order];simp))
  rw [hact,show g = u*b*a by unfold a; group, map_mul,map_mul, D.deep_action a ha hm,hs,
    mul_smul_comm,mul_one,mul_smul_comm,mul_one,smul_smul]
  exact ⟨_,rfl⟩

private theorem rotate_ne (ht : ¬ residueCharacteristic F ∣ 3) (hp : ¬ 3 ∣ m)
    (v : K₀ × K₀) (hv : v ≠ 0) :
    let r := vec v ∘ rotate m
    (r 0-r 2,r 1-r 2) ≠ v := by
  intro r hw
  have hx (i) : vec v i - vec v (rotate m i) = -(r 2) := by
    have hh : vec v i = r i - r 2 := by
      have h₁ : r 0 - r 2 = v.1 := congrArg Prod.fst hw
      have h₂ : r 1 - r 2 = v.2 := congrArg Prod.snd hw
      fin_cases i
      · exact h₁.symm
      · exact h₂.symm
      · exact (sub_self _).symm
    change vec v i - r i = _
    rw [hh,sub_right_comm,sub_self,zero_sub]
  have hfix := (rotate_diff (three_ne ht) hp _ _ hx).2
  exact hv (Prod.ext (hfix 0) (hfix 1))

include hh hm hp hψ hβ in
set_option maxHeartbeats 500000 in
theorem ad_trace (ht : ¬ residueCharacteristic F ∣ 3) (z : Eˣ)
    (hz : ord E (z:E) = ((-(m:ℤ)):WithTop ℤ)) :
    (Representation.linHom D.Λ D.Λ).character (D.torus z) = 1 := by
  letI := residueFieldFintype F
  have hdim : Fintype.card (K₀ × K₀) = Module.finrank ℂ (D.V →ₗ[ℂ] D.V) := by
    rw [Fintype.card_prod,Module.finrank_linearMap,D.dimension (by exact ⟨h,by omega⟩)]
    rfl
  let b := basisOfLinearIndependentOfCardEqFinrank
    (D.independent hh hm hp hψ hβ) hdim
  have hb (v : K₀ × K₀) : b v = D.Λ (D.transv hh hm v) := by simp [b]
  rw [Representation.character,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace,
      Finset.sum_eq_single 0]
  · have h1 : b 0 = 1 := by rw [hb,D.transv_zero hh hm,map_one]
    have ha : (Representation.linHom D.Λ D.Λ) (D.torus z) (b 0) = b 0 := by
      rw [h1]
      change D.Λ (D.torus z) * 1 * D.Λ (D.torus z)⁻¹ = 1
      rw [mul_one,←map_mul,mul_inv_cancel,map_one]
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,ha]
    simp
  · intro v _ hv
    let r := vec v ∘ rotate m
    let w := (r 0-r 2,r 1-r 2)
    have hw : w ≠ v := rotate_ne ht hp v hv
    obtain ⟨c,hc⟩ := D.torus_line hh hm z hz v
    change (Representation.linHom D.Λ D.Λ) (D.torus z) (D.Λ (D.transv hh hm v)) =
      c • D.Λ (D.transv hh hm w) at hc
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,hb,hc,←hb w]
    simp [Ne.symm hw]
  · simp

include hh hm hp hψ hβ in
theorem trace_regular (ht : ¬ residueCharacteristic F ∣ 3) (z : Eˣ)
    (hz : ord E (z:E) = ((-(m:ℤ)):WithTop ℤ)) :
    LinearMap.trace ℂ D.V (D.Λ (D.torus z)⁻¹) = (ξ z:ℂ)⁻¹ * sign (residueCard F) :=
  D.trace_of_ad ht ⟨h,by omega⟩ z (D.ad_trace hh hm hp hψ hβ ht z hz)

end Model

end

end GL3LLC.LocalRam
