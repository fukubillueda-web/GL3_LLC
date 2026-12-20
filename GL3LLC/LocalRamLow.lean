import GL3LLC.LocalRamHeisenberg
import GL3LLC.LocalRamHigh

/-!
# Even minimal shift exceeding the scalar shift

Each field digit contributes one conjugacy class in the middle
quotient with q² elements, and the regular trace is the sign of
Frobenius. After division by the dimension q the normalization
is precisely the rank-one square root normalization.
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

namespace Model

variable (D : Model (F:=F) (E:=E) hdeg hres pi hpi ψ m β ξ) (hm : m = 2*h)

def orbit (x : Eˣ) (u : ResidueField E × (K₀ × K₀)) : D.J :=
  let t := D.transv hh hm u.2
  t * D.torus (y₀ u.1) * (D.torus x * t * (D.torus x)⁻¹)⁻¹

theorem orbit_digit (x : Eˣ) (hord : ord E (x:E) = ((-(m:ℤ)):WithTop ℤ))
    (u : ResidueField E × (K₀ × K₀)) :
    digit (D.orbit hh hm x u).val (orbitDigit m (R₀ u.1) u.2) := by
  have ht := D.transv_digit hh hm u.2
  exact (ht.mul hh (field_digit hh u.1)).mul hh ((ht.conjugate x hord).inv hh)

theorem orbit_term (τ : ContinuousQuasiChar F) (x : Eˣ)
    (u : ResidueField E × (K₀ × K₀)) :
    D.traceTerm τ (D.torus x * D.orbit hh hm x u) =
      D.traceTerm τ (D.torus (x*y₀ u.1)) := by
  rw [← D.traceTerm_conj τ (D.torus x * D.transv hh hm u.2 * (D.torus x)⁻¹)
    (D.torus (x*y₀ u.1)),map_mul]
  congr 1
  unfold orbit
  group

private theorem normalize (q : ℕ) (hq : 0 < q) (a b p : ℂ) :
    a * ((Real.sqrt (q:ℝ):ℂ)⁻¹ * b) * p * q =
      (Real.sqrt (q:ℝ):ℂ)⁻¹ ^ 3 * ((q:ℂ)*q*(b*a)) * p := by
  have hs : (Real.sqrt (q:ℝ):ℂ) ^ 2 = (q:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  have hn : (Real.sqrt (q:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  rw [←hs]
  field_simp

variable [Algebra.IsSeparable F E]
  (he : ramificationIndex F E = 3) (ht : ¬ residueCharacteristic F ∣ 3)
  (hψ : ψ.conductor = -1)
  (ν : LocalQuasiCharData F) (c : F) (hc : TwistCoefficient F ψ ν c)
  (x : Eˣ) (hx : (x:E) = β + algebraMap F E c)
  (hβ : ord E β = ((-(m:ℤ)):WithTop ℤ)) (hp : ¬ 3 ∣ m)
local notation "d₀" => ν.conductor - 1
local notation "q₀" => residueCard F
local notation "δ₀" => discriminantDet F E
variable (hlin : ∀ u ∈ unitFiltration E (m/2+1),
    ξ u = (traceAddCharData F E ψ).character (β * ((u:E)-1)))
  (hs : S m (ν.conductor-1) = m)
local notation "ψ₁" => traceAddCharData F E ψ
local notation "χ₁" => (ξ * ν.character.compNorm : ContinuousQuasiChar E)
local notation "σ₀" => sign (residueCard F)
local notation "W₁" => LocalWeil.epsilon F
  (LocalWeil.induced F E (ξ * ν.character.compNorm)) ψ

include he ht hψ hc hx hβ hp hs

private theorem term_low (u : ResidueField E × (K₀ × K₀)) :
    D.traceTerm (δ₀ * ν.character) (D.torus x * D.orbit hh hm x u) =
      term E (ψ₁) χ₁ x (y₀ u.1) * σ₀ := by
  have hord := order_shift (hdeg:=hdeg) (hres:=hres) ν c hc x hx hβ hp m hs
  have hz : ord E ((x*y₀ u.1:Eˣ):E) = ((-(m:ℤ)):WithTop ℤ) := by
    rw [Units.val_mul,ord_mul,hord,ord_coe_eq_unitOrder E (y₀ u.1),digit_unit_order]
    simp
  rw [D.orbit_term,D.traceTerm_torus _ _ _ (D.trace_regular hh hm hp hψ hβ ht _ hz),
    rectifier_term (hdeg:=hdeg) (hres:=hres) he ht m ν.character _ hz,
    show σ₀^m = 1 by rw [hm,pow_mul,sign_sq,one_pow],one_mul]
  simp [term]

include hh hm hlin in
set_option maxHeartbeats 700000 in
theorem compare_low (s : ℂ) :
    W₁ s = (D.auto.cls.twist (δ₀ * ν.character)).eps ψ s := by
  letI := residueFieldFintype E
  letI := residueFieldFintype F
  have hev : Even m := ⟨h,by omega⟩
  have hE := trace_conductor F E (by rwa [hdeg]) ψ hψ
  have hord := order_shift (hdeg:=hdeg) (hres:=hres) ν c hc x hx hβ hp m hs
  have hl := linear_shift (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi) ν c hc x hx hlin m hs
  let χ : LocalQuasiCharData E :=
    ⟨χ₁,m+1,conductor E (ψ₁) hE χ₁ m (by omega) (x:E) hord hl⟩
  obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma E χ (ψ₁)) := AdmissibleGamma.exists_admissible
  have hst := stationary_even E pi hpi h hh _ hE χ (show m+1 = 2*h+1 by omega)
    x (by rw [←hm]; exact hord) (by rw [show h+1 = m/2+1 by omega];exact hl) Γ
  have hy := D.orbit_digit hh hm x hord
  have hb := orbit_bijective (hdeg:=hdeg) (hres:=hres) ht hp
  have hgj := D.gj he ht hψ ν c hc x hx hβ hp m hs ((h:ℤ)+1) (h:ℤ)
    (by omega) (by omega) (by omega) (by omega) (D.orbit hh hm x)
    (fun u => (hy u).mem hh)
    (fun i j hij => hb.injective (((hy i).congr hh (hy j)).mp hij)) (by
      intro g hg
      obtain ⟨v,hv,_⟩ := unique_digit (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi) hh g hg
      obtain ⟨u,hu⟩ := hb.surjective v
      exact ⟨u,((hy u).congr hh hv).mpr hu⟩) s
  have hsum : (∑ u, D.traceTerm (δ₀ * ν.character) (D.torus x * D.orbit hh hm x u)) =
      (q₀:ℂ)*q₀*((∑ y, term E (ψ₁) χ₁ x (y₀ y))*σ₀) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [D.term_low hh hm he ht hψ ν c hc x hx hβ hp hs,
      Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
    rfl
  have hq : 0 < q₀ := Fintype.card_pos
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℂ) (M:=D.V)).ne' :
    (Module.finrank ℂ D.V:ℂ) ≠ 0)
  change LocalWeil.epsilon F (LocalWeil.induced F E χ.character) ψ s * _ = _
  rw [hgj,hsum,normalizer,if_pos hev,D.dimension hev,
    induced_delta (hdeg:=hdeg) (hres:=hres) he ht hψ m χ rfl Γ s,hst,
    residueCard_eq_of_residueDegree_eq_one F E hres]
  exact normalize _ hq _ _ _

end Model

end

end GL3LLC.LocalRam
