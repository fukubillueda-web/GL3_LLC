import GL3LLC.LocalRamIndex

/-!
# Local inducing types and the trace form of Godement–Jacquet

We retain a finite dimensional inducing representation. Its trace is
formed by summing the functional equations for individual coefficients.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam

open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open CubicInductionConstant EpsilonPower AutomorphicCubic CubicIwahoriBasis
open IwahoriUnits Section17IwahoriPowers GodementJacquet IwahoriTopology
open Section17Supercuspidal VectorInduction RankThree CubicStationaryArithmetic
open scoped Classical

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  {hdeg : Module.finrank F E = 3} {hres : residueDegree F E = 1}
  {pi : ringOfIntegers E} {hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)}
  {ψ : LocalAddCharData F} {m : ℕ} {β : E} {ξ : ContinuousQuasiChar E}

/-- Restrictions and normalization of the local type. The dimension input
is the general Heisenberg index formula, and the normalized determinant
on Eˣ has p-power order by the choice of the extension. -/
structure Model {F E : Type} [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (ψ : LocalAddCharData F) (m : ℕ) (β : E) (ξ : ContinuousQuasiChar E) where
  level : 0 < m
  J : Subgroup (Group3 F)
  V : Type
  [add : AddCommGroup V]
  [modul : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  [nonzero : Nontrivial V]
  Λ : Representation ℂ J V
  superc : IsSupercuspidal (rep J Λ)
  field_mem : ∀ z, embUnit F E hdeg hres pi hpi z ∈ J
  scalar_on : ∀ z, Odd m ∨ (∃ t : Fˣ,
      z / Units.map (algebraMap F E).toMonoidHom t ∈ unitFiltration E 1) →
    Λ ⟨_,field_mem z⟩ = (ξ z : ℂ) • (1 : Module.End ℂ V)
  primary : ∀ z, ∃ r : ℕ,
    LinearMap.det ((ξ z : ℂ)⁻¹ • Λ ⟨_,field_mem z⟩) ^ (residueCharacteristic F ^ r) = 1
  deep : U F ((m/2+1:ℕ):ℤ) (by omega) ≤ J
  character : ∀ g (hg : g ∈ U F ((m/2+1:ℕ):ℤ) (by omega)),
    Λ ⟨g,deep hg⟩ = (ψ.character (emb F E hdeg hres pi hpi β * (g.val-1)).trace : ℂ) •
      (1 : Module.End ℂ V)
  middle : ∀ (h : ℕ) (hh : 0 < h), m = 2*h → U F (h:ℤ) (by omega) ≤ J
  heisenberg : (Module.finrank ℂ V)^2 =
    (simpleGroup F E hdeg hres pi hpi m).relIndex
      (principalProduct F E hdeg hres pi hpi ((m+1)/2) (by omega))

attribute [instance] Model.add Model.modul Model.finite Model.nonzero

namespace Model

variable (D : Model (F:=F) (E:=E) hdeg hres pi hpi ψ m β ξ)

def auto : Auto F where
  space := space D.J D.Λ
  rep := rep D.J D.Λ
  superc := D.superc

def torus : Eˣ →* D.J :=
  (embUnit F E hdeg hres pi hpi).codRestrict D.J D.field_mem

theorem scalar (z : Eˣ) (hz : Odd m ∨ (3:ℤ) ∣ unitOrder E z) :
    D.Λ (D.torus z) = (ξ z:ℂ) • (1 : Module.End ℂ D.V) :=
  D.scalar_on z (hz.imp_right (scalar_of_order (hdeg:=hdeg) (hres:=hres) z))

theorem dimension (hm : Even m) : Module.finrank ℂ D.V = residueCard F := by
  obtain ⟨h,he⟩ := hm
  have hpos := D.level
  apply (Nat.pow_left_inj (show 2 ≠ 0 by decide)).mp
  refine D.heisenberg.trans ?_
  simp only [simpleGroup,show m/2+1 = h+1 by omega,show (m+1)/2 = h by omega]
  exact principal_index (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi) (h:=h) (by omega)

theorem dimension_odd (hm : Odd m) : Module.finrank ℂ D.V = 1 := by
  obtain ⟨h,he⟩ := hm
  apply (Nat.pow_left_inj (show 2 ≠ 0 by decide)).mp
  refine D.heisenberg.trans ?_
  simp only [simpleGroup,show m/2+1 = (m+1)/2 by omega,Subgroup.relIndex_self,one_pow]

def traceTerm (ν : ContinuousQuasiChar F) (k : D.J) : ℂ :=
  (ψ.character k.val.val.trace : ℂ) * (ν (Matrix.GeneralLinearGroup.det k.val) : ℂ)⁻¹ *
    LinearMap.trace ℂ D.V (D.Λ k⁻¹)

theorem traceTerm_conj (ν : ContinuousQuasiChar F) (g k : D.J) :
    D.traceTerm ν (g*k*g⁻¹) = D.traceTerm ν k := by
  have he : (g.val*k.val*g.val⁻¹).val.trace = k.val.val.trace := by
    rw [Units.val_mul,Units.val_mul,Matrix.trace_mul_comm,← mul_assoc,Units.inv_mul,one_mul]
  have hd : Matrix.GeneralLinearGroup.det (g.val*k.val*g.val⁻¹) =
      Matrix.GeneralLinearGroup.det k.val := by
    rw [map_mul,map_mul,map_inv,mul_comm _ (Matrix.GeneralLinearGroup.det k.val),
      mul_inv_cancel_right]
  unfold traceTerm
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,he,hd,mul_inv_rev,inv_inv,
    mul_inv_rev, map_mul D.Λ, map_mul D.Λ,LinearMap.trace_mul_comm, mul_assoc (D.Λ _),←map_mul D.Λ,
    inv_mul_cancel,map_one D.Λ,mul_one]

private def eval (p : Module.Dual ℂ D.V) : Module.Dual ℂ (space D.J D.Λ) :=
  p.comp ((LinearMap.proj 1).comp (space D.J D.Λ).subtype)

private def coeff (ν : ContinuousQuasiChar F) (v : D.V) (p : Module.Dual ℂ D.V)
    (g : Group3 F) : ℂ :=
  D.eval p (twist F (rep D.J D.Λ) ν g (includeOne D.J D.Λ v))

private theorem eval_on (ν : ContinuousQuasiChar F) (p : Module.Dual ℂ D.V)
    (g : D.J) (w : space D.J D.Λ) :
    D.eval p (twist F (rep D.J D.Λ) ν g.val w) =
      (ν (Matrix.GeneralLinearGroup.det g.val):ℂ) * p (D.Λ g (w.val 1)) := by
  rw [twist_apply,map_smul,smul_eq_mul]
  change _ * p ((rep D.J D.Λ g.val w).val 1) = _
  have he := w.property.1 g 1
  rw [mul_one] at he
  rw [rep_apply,one_mul,he]

private theorem coeff_on (ν : ContinuousQuasiChar F) (v : D.V) (p : Module.Dual ℂ D.V)
    (g : D.J) : D.coeff ν v p g.val =
      (ν (Matrix.GeneralLinearGroup.det g.val):ℂ) * p (D.Λ g v) := by
  rw [coeff,eval_on,includeOne_one]

private theorem coeff_phase (hψ : ψ.conductor = -1) (ν : ContinuousQuasiChar F)
    (b : D.J) (N : ℤ) (hn : 0 < N) (hle : U F N hn ≤ D.J)
    (hphase : ∀ u (hu : u ∈ U F N hn), (ν (Matrix.GeneralLinearGroup.det u):ℂ) •
      D.Λ ⟨u,hle hu⟩ = (ψ.character (b.val.val * (u.val-1)).trace : ℂ) •
        (1 : Module.End ℂ D.V))
    (v : D.V) (p : Module.Dual ℂ D.V) (hp : p v = 1) :
    LinearPhase F ψ b.val N hn (D.coeff ν v p) ∧
    IsCoefficient F (twist F (rep D.J D.Λ) ν) (D.coeff ν v p) := by
  have hleft (u) (hu : u ∈ U F N hn) (w : space D.J D.Λ) :
      D.eval p (twist F (rep D.J D.Λ) ν u w) =
      (ψ.character (b.val.val * (u.val-1)).trace : ℂ) * D.eval p w := by
    have hh := LinearMap.congr_fun (hphase u hu) (w.val 1)
    have he := D.eval_on ν p ⟨u,hle hu⟩ w
    rw [he,← smul_eq_mul,← map_smul]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply] at hh
    rw [hh,map_smul,smul_eq_mul]
    rfl
  refine ⟨⟨?_,?_⟩,includeOne D.J D.Λ v,D.eval p,fun _ => rfl,?_⟩
  · simpa only [Subgroup.coe_one,map_one,Units.val_one,one_mul,Module.End.one_apply,hp]
      using D.coeff_on ν v p 1
  · intro u hu g
    rw [coeff,map_mul,Module.End.mul_apply,hleft u hu]
    rfl
  · obtain ⟨n,hb⟩ := exists_layer F b.val.val
    let M := max N ((n:ℤ)+1)
    have hNM : N ≤ M := le_max_left _ _
    have hm : 0 < M := hn.trans_le hNM
    have hdual : InIwahoriPower F (1-M) b.val.val :=
      inIwahoriPower_antitone F (by unfold M; omega) hb
    refine ⟨U F M hm,isOpen_U F M hm,?_⟩
    intro u hu w
    have htr := (IwahoriTraceDual.trace_dual F ψ hψ M b.val.val).mpr hdual _
      ((mem_U F M hm u).mp hu)
    rw [hleft u (U_antitone F hn hm hNM hu), Matrix.trace_mul_comm, htr, Units.val_one,one_mul]

set_option maxHeartbeats 1000000 in
/-- Equation tame-cubic-GJ-finite, with the measure and s-power evaluated. -/
theorem trace_formula (hψ : ψ.conductor = -1) (ν : ContinuousQuasiChar F)
    (b : D.J) (S : ℕ) (N R : ℤ) (hn' : N = ((S/2+1:ℕ):ℤ))
    (he : R = (S:ℤ)+1-N) (hr : 0 < R) (hn : 0 < N)
    (hb : InIwahoriPower F (-(S:ℤ)) b.val.val)
    (hi : InIwahoriPower F (S:ℤ) (b.val⁻¹).val)
    (hd : ord F b.val.val.det = ((-(S:ℤ)):WithTop ℤ))
    (hle : U F N hn ≤ D.J)
    (hphase : ∀ u (hu : u ∈ U F N hn), (ν (Matrix.GeneralLinearGroup.det u):ℂ) •
      D.Λ ⟨u,hle hu⟩ = (ψ.character (b.val.val * (u.val-1)).trace : ℂ) •
        (1 : Module.End ℂ D.V))
    {ι : Type} [Fintype ι] (y : ι → D.J) (hy : ∀ i, (y i).val ∈ U F R hr)
    (hsep : ∀ i j, (y i).val⁻¹ * (y j).val ∈ U F N hn → i=j)
    (hcover : ∀ g ∈ U F R hr, ∃ i, (y i).val⁻¹ * g ∈ U F N hn) (s : ℂ) :
    (D.auto.cls.twist ν).eps ψ s * (Module.finrank ℂ D.V : ℂ) =
      normalizer F S * (∑ i, D.traceTerm ν (b * y i)) * power F (S:ℤ) s := by
  let e := Module.finBasis ℂ D.V
  have ht (i) : D.traceTerm ν (b * y i) =
      ∑ j, summand F ψ b.val (D.coeff ν (e j) (e.coord j)) (y i).val := by
    let k := b * y i
    have hval (j) : D.coeff ν (e j) (e.coord j) (b.val * (y i).val)⁻¹ =
        (ν (Matrix.GeneralLinearGroup.det k.val):ℂ)⁻¹ * e.coord j (D.Λ k⁻¹ (e j)) := by
      have h := D.coeff_on ν (e j) (e.coord j) k⁻¹
      rw [Subgroup.coe_inv,map_inv,map_inv,Units.val_inv_eq_inv_val] at h
      exact h
    simp only [traceTerm,summand,hval,LinearMap.trace_eq_matrix_trace ℂ e,
      Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Module.Basis.coord_apply,
      Finset.mul_sum, mul_assoc]
    rfl
  have hj (j) := D.coeff_phase hψ ν b N hn hle hphase (e j) (e.coord j)
    (by simp [Module.Basis.coord_apply])
  have hg (j) := finite_formula F E hdeg hres pi hpi _
    (supercuspidal_twist F _ D.superc (canonicalLocalQuasiCharData F ν)) ψ hψ S N R
    hn' he hr hn b.val hb hi hd _ (hj j).1 (hj j).2 (fun i => (y i).val)
    hy hsep (fun g h _ => hcover g h) s
  rw [← Auto.cls_twist,Auto.eps_cls _ _ hψ]
  simp_rw [ht]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
  simp_rw [← hg]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  rfl

variable [Algebra.IsSeparable F E]
  (he : ramificationIndex F E = 3) (ht : ¬ residueCharacteristic F ∣ 3)
  (hψ : ψ.conductor = -1)
  (ν : LocalQuasiCharData F) (c : F) (hc : TwistCoefficient F ψ ν c)
  (x : Eˣ) (hx : (x:E) = β + algebraMap F E c)
  (hβ : ord E β = ((-(m:ℤ)):WithTop ℤ)) (hp : ¬ 3 ∣ m)
local notation "B₀" => emb F E hdeg hres pi hpi
local notation "j₀" => embUnit F E hdeg hres pi hpi
local notation "d₀" => ν.conductor - 1
local notation "q₀" => residueCard F
local notation "δ₀" => discriminantDet F E

omit [Algebra.IsSeparable F E] in
theorem torus_val (z : Eˣ) : (D.torus z).val = j₀ z := rfl

include he ht hψ hc hx hβ hp in
set_option maxHeartbeats 300000 in
theorem gj (n : ℕ) (hs : S m (ν.conductor-1) = n)
    (N R : ℤ) (hn' : N = ((n/2+1:ℕ):ℤ)) (hR : R = (n:ℤ)+1-N)
    (hr : 0 < R) (hn : 0 < N)
    {ι : Type} [Fintype ι] (y : ι → D.J) (hy : ∀ i, (y i).val ∈ U F R hr)
    (hsep : ∀ i j, (y i).val⁻¹ * (y j).val ∈ U F N hn → i=j)
    (hcover : ∀ g ∈ U F R hr, ∃ i, (y i).val⁻¹ * g ∈ U F N hn) (s : ℂ) :
    (D.auto.cls.twist (δ₀ * ν.character)).eps ψ s * (Module.finrank ℂ D.V : ℂ) =
      normalizer F n * (∑ i, D.traceTerm (δ₀ * ν.character) (D.torus x * y i)) *
        power F (n:ℤ) s := by
  have hord : ord E (x:E) = ((-(n:ℤ)):WithTop ℤ) := by
    rw [hx,← hs]
    exact shift_order F E hdeg hres m hp β hβ ψ ν c hc
  obtain ⟨hb,hi,hd⟩ := embUnit_depth F E hdeg hres pi hpi n x hord
  have hmn : m ≤ n := hs ▸ (show m ≤ S m (ν.conductor-1) from le_max_left _ _)
  have hle := U_antitone F (show 0 < ((m/2+1:ℕ):ℤ) by omega) hn (by omega)
  refine D.trace_formula hψ (δ₀ * ν.character) (D.torus x) n N R hn' hR hr hn
    hb hi hd (hle.trans D.deep) ?_ y hy hsep hcover s
  intro u hu
  have hdet := det_phase_N F ψ ν c hc m (u.val-1)
    (by rw [hs,← hn'];exact hu) (Matrix.GeneralLinearGroup.det u) (by rw [add_sub_cancel];rfl)
  have hδ := LocalRam.determinant_unit F E hdeg he ht (Matrix.GeneralLinearGroup.det u)
    ((mem_unitGroup_iff_ord_eq_zero F _).mpr (ord_det_unit F N hn u hu))
  rw [ContinuousQuasiChar.mul_apply,hδ,one_mul,hdet,D.character u (hle hu),
    smul_smul,torus_val,trace_shift_mul F E hdeg hres pi hpi β c x hx,
    ContinuousAddChar.map_add_eq_mul,Units.val_mul,mul_comm]

theorem traceTerm_torus (ν : ContinuousQuasiChar F) (z : Eˣ) (r : ℂ)
    (h : LinearMap.trace ℂ D.V (D.Λ (D.torus z)⁻¹) = (ξ z : ℂ)⁻¹ * r) :
    D.traceTerm ν (D.torus z) =
      term E (traceAddCharData F E ψ) (ξ * ν.compNorm) z 1 * r := by
  rw [traceTerm,h,torus_val,embUnit_val,trace_emb,det_embUnit,term,Units.val_one,mul_one,mul_one,
    ContinuousQuasiChar.mul_apply,Units.val_mul,mul_inv,traceAddCharData_apply]
  change _ = ((ξ z:ℂ)⁻¹ * (ν (normUnits F E z) : ℂ)⁻¹ * _) * r
  ring

omit [Algebra.IsSeparable F E] in
theorem torus_scalar (z : Eˣ) (h : Odd m ∨ (3:ℤ) ∣ unitOrder E z) :
    D.Λ (D.torus z)⁻¹ = (ξ z : ℂ)⁻¹ • (1 : Module.End ℂ D.V) := by
  have hi : unitOrder E z⁻¹ = -unitOrder E z := by
    apply WithTop.coe_injective
    rw [← ord_coe_eq_unitOrder,Units.val_inv_eq_inv_val,ord_inv,ord_coe_eq_unitOrder]
    simp
  rw [←map_inv]
  have hk := D.scalar z⁻¹ (by rw [hi];simpa using h)
  rw [map_inv ξ,Units.val_inv_eq_inv_val] at hk
  exact hk

theorem traceTerm_scalar (ν : ContinuousQuasiChar F) (z : Eˣ)
    (h : Odd m ∨ (3:ℤ) ∣ unitOrder E z) :
    D.traceTerm ν (D.torus z) =
      term E (traceAddCharData F E ψ) (ξ * ν.compNorm) z 1 * (Module.finrank ℂ D.V : ℂ) := by
  apply D.traceTerm_torus
  rw [D.torus_scalar z h,map_smul,LinearMap.trace_one,smul_eq_mul]

end Model

end

end GL3LLC.LocalRam
