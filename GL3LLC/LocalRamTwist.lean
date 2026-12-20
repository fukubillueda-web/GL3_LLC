import GL3LLC.LocalRamType

/-!
# The shift, conductor and one-term comparison

The determinant phase on the test layer also gives linearization of
the norm twist on the embedded field. Its coefficient has exact order
-S, so the stationary formula on the extension has Swan exponent S.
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
variable (hlin : ∀ u ∈ unitFiltration E (m/2+1),
    ξ u = (traceAddCharData F E ψ).character (β * ((u:E)-1)))
  (n : ℕ) (hs : S m (ν.conductor-1) = n)
local notation "ψ₁" => traceAddCharData F E ψ
local notation "χ₁" => (ξ * ν.character.compNorm : ContinuousQuasiChar E)
local notation "σ₀" => sign (residueCard F)
local notation "W₁" => LocalWeil.epsilon F
  (LocalWeil.induced F E (ξ * ν.character.compNorm)) ψ

section Shift

include hdeg hres hx hβ hp hc hs in
omit [Algebra.IsSeparable F E] in
theorem order_shift : ord E (x:E) = ((-(n:ℤ)):WithTop ℤ) := by
  rw [hx,←hs]
  exact shift_order F E hdeg hres m hp β hβ ψ ν c hc

include hdeg hres pi hpi hc hx hs hlin in
theorem linear_shift (u : Eˣ) (hu : u ∈ unitFiltration E (n/2+1)) :
    (ξ * ν.character.compNorm : ContinuousQuasiChar E) u =
      (traceAddCharData F E ψ).character ((x:E) * ((u:E)-1)) := by
  have hmn : m ≤ n := hs ▸ (show m ≤ S m (ν.conductor-1) from le_max_left _ _)
  let j := embUnit F E hdeg hres pi hpi
  have hU := (IwahoriPlaneField.embUnit_mem_U_iff F E hdeg hres pi hpi
    (n/2+1) (by omega) u).mpr hu
  have hdet := det_phase_N F ψ ν c hc m ((j u).val-1)
    (by rw [hs];exact hU) (Matrix.GeneralLinearGroup.det (j u)) (by rw [add_sub_cancel];rfl)
  have tr : ((j u).val - 1).trace = Algebra.trace F E ((u:E)-1) := by
    rw [←trace_emb F E hdeg hres pi hpi,map_sub,map_one]
    rfl
  unfold j at hdet tr
  rw [det_embUnit,tr] at hdet
  rw [ContinuousQuasiChar.mul_apply,hlin u (unitFiltration_antitone E (by omega) hu),
    hx,add_mul,ContinuousAddChar.map_add_eq_mul,traceAddCharData_apply,
    traceAddCharData_apply,← Algebra.smul_def,map_smul,smul_eq_mul]
  exact congrArg (_ * ·) hdet

include hdeg hres he ht in
theorem rectifier_term (ν : ContinuousQuasiChar F) (z : Eˣ)
    (hz : ord E (z:E) = ((-(n:ℤ)):WithTop ℤ)) :
    term E (traceAddCharData F E ψ) (ξ * (discriminantDet F E * ν).compNorm) z 1 =
      sign (residueCard F)^n * term E (traceAddCharData F E ψ) (ξ * ν.compNorm) z 1 := by
  have hv : ord F (normUnits F E z:F) = ((-(n:ℤ)):WithTop ℤ) := by
    rw [coe_normUnits,ord_norm,hres,one_nsmul,hz]
  have hd := determinant F E hdeg he ht (normUnits F E z) n hv
  unfold term
  rw [mul_one,ContinuousQuasiChar.mul_apply,ContinuousQuasiChar.mul_apply]
  change ((↑(ξ z * (discriminantDet F E * ν) (normUnits F E z)) : ℂ)⁻¹ * _) =
    _ * ((↑(ξ z * ν (normUnits F E z)) : ℂ)⁻¹ * _)
  rw [ContinuousQuasiChar.mul_apply,Units.val_mul,Units.val_mul,Units.val_mul,hd,
    mul_inv,mul_inv,mul_inv,←inv_pow,sign_inv]
  ring

include hdeg hres he ht hψ in
theorem induced_delta (χ : LocalQuasiCharData E) (hχ : χ.conductor = n+1)
    (Γ : AdmissibleGamma E χ (traceAddCharData F E ψ)) (s : ℂ) :
    LocalWeil.epsilon F (LocalWeil.induced F E χ.character) ψ s =
      sign (residueCard F) * deltaFinite χ (traceAddCharData F E ψ) Γ *
        power F (n:ℤ) s := by
  have hE := trace_conductor F E (by rwa [hdeg]) ψ hψ
  have h : (χ.conductor:ℤ) + (traceAddCharData F E ψ).conductor = (n:ℤ) := by omega
  rw [LocalWeil.epsilon_induced F E ψ χ Γ,induction_constant F E hdeg he ht ψ hψ,
    LocalWeil.lineEpsilon,h,power_eq_of_residueDegree_one F E hres,mul_assoc]

end Shift

/-- The stationary unit sum is unchanged by adjoining a lower-depth
character and moving the critical point by its linearizer. -/
theorem stationary_ratio (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (π : ringOfIntegers K)
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π:K))
    (Ψ : LocalAddCharData K) (hΨ : Ψ.conductor = -1)
    (m r : ℕ) (hr : m < 2*r) (b : K) (X Z : Kˣ) (hx : (X:K) = b + (Z:K))
    (hxv : ord K (X:K) = ((-((2*r:ℕ):ℤ)):WithTop ℤ))
    (hzv : ord K (Z:K) = ((-((2*r:ℕ):ℤ)):WithTop ℤ))
    (χ : ContinuousQuasiChar K) (ν μ : LocalQuasiCharData K)
    (hn : ν.conductor = 2*r+1) (hm : μ.conductor = 2*r+1)
    (hμ : μ.character = χ * ν.character)
    (hχ : ∀ u ∈ unitFiltration K (m/2+1), χ u = Ψ.character (b * ((u:K)-1)))
    (hl : ∀ u ∈ unitFiltration K (r+1), ν.character u = Ψ.character ((Z:K) * ((u:K)-1)))
    (Γ : AdmissibleGamma K ν Ψ) (Γ' : AdmissibleGamma K μ Ψ) :
    deltaFinite μ Ψ Γ' * term K Ψ ν.character Z 1 =
      term K Ψ μ.character X 1 * deltaFinite ν Ψ Γ := by
  letI := residueFieldFintype K
  have hp : 0 < r := by omega
  have hl' (u : Kˣ) (hu : u ∈ unitFiltration K (r+1)) :
      μ.character u = Ψ.character ((X:K) * ((u:K)-1)) := by
    rw [hμ,ContinuousQuasiChar.mul_apply,hχ u (unitFiltration_antitone K (by omega) hu),hl u hu,
      hx,add_mul,ContinuousAddChar.map_add_eq_mul]
  have he (y : Kˣ) (hy : y ∈ unitFiltration K r) :
      term K Ψ μ.character X y * term K Ψ ν.character Z 1 =
      term K Ψ μ.character X 1 * term K Ψ ν.character Z y := by
    rw [term_split K Ψ μ.character X y,term_split K Ψ ν.character Z y,
      hμ,ContinuousQuasiChar.mul_apply,hχ y (unitFiltration_antitone K (by omega) hy),
      hx,add_mul,ContinuousAddChar.map_add_eq_mul,Units.val_mul,Units.val_mul]
    field_simp
  rw [stationary_even K π hπ r hp Ψ hΨ μ hm X hxv hl' Γ',
    stationary_even K π hπ r hp Ψ hΨ ν hn Z hzv hl Γ,
    mul_assoc,mul_left_comm (term K Ψ μ.character X 1),Finset.sum_mul,
    Finset.mul_sum (a:=term K Ψ μ.character X 1)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun z _ => he _ (digitUnit_mem K π hπ r hp z))

theorem term_ne (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (Ψ : LocalAddCharData K) (χ : ContinuousQuasiChar K)
    (X Y : Kˣ) : term K Ψ χ X Y ≠ 0 :=
  mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (Units.ne_zero _)

include he ht hψ hc hx hβ hp hlin hdeg hres pi hpi in
set_option maxHeartbeats 600000 in
/-- Scalar-Tate and tame variation combined, for an even wild twist. -/
theorem weil_high (a : ℕ) (hd : ν.conductor - 1 = 2*a)
    (hlt : m < 3*(ν.conductor - 1)) (u : Fˣ) (hu : (u:F) = c)
    (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    W₁ s * term F ψ ν.character u 1 ^ 3 =
      term E (ψ₁) χ₁ x 1 * LocalWeil.lineEpsilon F ν ψ Γ s ^ 3 := by
  subst c
  have hE := trace_conductor F E (by rwa [hdeg]) ψ hψ
  have hν : ν.conductor = 2*a+1 := by omega
  obtain ⟨hμ,htw⟩ := TameHighNorm.high_norm F E 3 he ψ hE ν (2*a) hν (by omega) u hc
  let z : Eˣ := Units.map (algebraMap F E).toMonoidHom u
  let μ : LocalQuasiCharData E := ⟨ν.character.compNorm,3*(2*a)+1,hμ⟩
  have hz : TwistCoefficient E (ψ₁) μ (z:E) := htw μ rfl
  have hs : S m (ν.conductor-1) = 2*(3*a) := by unfold S;omega
  have hord := order_shift (hdeg:=hdeg) (hres:=hres) ν (u:F) hc x hx hβ hp _ hs
  have hl := linear_shift (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi) ν (u:F) hc x hx hlin _ hs
  let χ : LocalQuasiCharData E :=
    ⟨χ₁,2*(3*a)+1,conductor E (ψ₁) hE χ₁ _ (by omega) (x:E) hord hl⟩
  have hm : μ.conductor = 2*(3*a)+1 := by dsimp [μ];omega
  have hzv := (hz.1.resolve_left (fun h => z.ne_zero h.2)).2
  have hzl := hz.2
  rw [hm,Nat.add_sub_cancel] at hzv hzl
  rw [show 2*(3*a)/2+1 = 3*a+1 by omega] at hzl
  obtain ⟨Γ₁⟩ : Nonempty (AdmissibleGamma E μ (ψ₁)) := AdmissibleGamma.exists_admissible
  obtain ⟨Γ₂⟩ : Nonempty (AdmissibleGamma E χ (ψ₁)) := AdmissibleGamma.exists_admissible
  have hr := stationary_ratio E pi hpi (ψ₁) hE m (3*a) (by omega) β x z hx hord hzv
    ξ μ χ hm rfl rfl hlin hzl Γ₁ Γ₂
  have hn : normUnits F E z = u^3 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,← hdeg]
    exact Algebra.norm_algebraMap (R:=F) (S:=E) (u:F)
  have htψ : (ψ₁).character (z:E) = ψ.character (u:F)^3 := by
    change ψ.character (Algebra.trace F E (algebraMap F E (u:F))) = _
    rw [Algebra.trace_algebraMap,hdeg]
    exact AddChar.map_nsmul_eq_pow ψ.character.toAddChar _ _
  have hv : μ.character z = ν.character u ^ 3 := by
    change ν.character (normUnits F E z) = _
    rw [hn,map_pow]
  have heq : term E (ψ₁) μ.character z 1 = term F ψ ν.character u 1 ^ 3 := by
    rw [term,term,Units.val_one,Units.val_one,mul_one,mul_one,mul_one,mul_one,hv,htψ,
      Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,←inv_pow,←mul_pow]
  have hw := wild_permutation F E hdeg he ht ψ hψ ν (2*a) hν (by omega) u hc Γ s
  rw [pow_mul, sign_sq,one_pow,one_mul] at hw
  change LocalWeil.epsilon F (LocalWeil.induced F E μ.character) ψ s = _ at hw
  rw [induced_delta (hdeg:=hdeg) (hres:=hres) he ht hψ _ μ hm Γ₁ s] at hw
  change LocalWeil.epsilon F (LocalWeil.induced F E χ.character) ψ s * _ =
    term E (ψ₁) χ.character x 1 * _
  rw [induced_delta (hdeg:=hdeg) (hres:=hres) he ht hψ (2*(3*a)) χ rfl Γ₂ s,
    ← hw,← heq]
  linear_combination (σ₀ * power F ((2*(3*a):ℕ):ℤ) s) * hr

namespace Model

variable (D : Model (F:=F) (E:=E) hdeg hres pi hpi ψ m β ξ)

include he ht hψ hc hx hβ hp hs

theorem gj_odd (ho : Odd n) (s : ℂ) :
    (D.auto.cls.twist (δ₀ * ν.character)).eps ψ s = σ₀^n * term E (ψ₁) χ₁ x 1 * power F (n:ℤ) s := by
  let N : ℤ := ((n/2+1:ℕ):ℤ)
  have hn : 0 < N := by unfold N; omega
  have hr : N = (n:ℤ)+1-N := by obtain ⟨k,hk⟩ := ho; unfold N; omega
  have hord : ord E (x:E) = ((-(n:ℤ)):WithTop ℤ) := by
    rw [hx,←hs]
    exact shift_order F E hdeg hres m hp β hβ ψ ν c hc
  have hu : unitOrder E x = -(n:ℤ) := by
    apply WithTop.coe_injective
    rw [←ord_coe_eq_unitOrder,hord]
    simp
  have hh : Odd m ∨ (3:ℤ) ∣ unitOrder E x := by
    rw [hu]
    unfold S at hs
    rcases le_total m (3*(ν.conductor-1)) with h|h
    · rw [max_eq_right h] at hs
      right
      omega
    · rw [max_eq_left h] at hs
      exact Or.inl (hs.symm ▸ ho)
  have h := D.gj he ht hψ ν c hc x hx hβ hp n hs N N rfl hr hn hn
    (fun _ : Unit => 1) (fun _ => (U F N hn).one_mem)
    (fun i j _ => Subsingleton.elim i j) (fun g hg => ⟨(),by simpa⟩) s
  rw [normalizer,if_neg (Nat.not_even_iff_odd.mpr ho),Fintype.sum_unique,mul_one,one_mul,
    D.traceTerm_scalar _ x hh,rectifier_term (hdeg:=hdeg) (hres:=hres) he ht n ν.character x hord] at h
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℂ) (M:=D.V)).ne' :
    (Module.finrank ℂ D.V:ℂ) ≠ 0)
  rw [h]
  ring

include hlin in
theorem compare_odd (ho : Odd n) (s : ℂ) :
    W₁ s = (D.auto.cls.twist (δ₀ * ν.character)).eps ψ s := by
  have hE := trace_conductor F E (by rwa [hdeg]) ψ hψ
  have hord := order_shift (hdeg:=hdeg) (hres:=hres) ν c hc x hx hβ hp n hs
  have hl := linear_shift (hdeg:=hdeg) (hres:=hres) (pi:=pi) (hpi:=hpi) ν c hc x hx hlin n hs
  have hpos : 0 < n := by obtain ⟨k,hk⟩ := ho;omega
  let χ : LocalQuasiCharData E := ⟨χ₁,n+1,conductor E (ψ₁) hE χ₁ n hpos (x:E) hord hl⟩
  obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma E χ (ψ₁)) := AdmissibleGamma.exists_admissible
  change LocalWeil.epsilon F (LocalWeil.induced F E χ.character) ψ s = _
  rw [induced_delta (hdeg:=hdeg) (hres:=hres) he ht hψ n χ rfl Γ s,
    stationary_odd E _ hE χ n rfl ho x hord hl Γ,
    D.gj_odd he ht hψ ν c hc x hx hβ hp n hs ho]
  obtain ⟨k,hk⟩ := ho
  rw [hk,pow_succ,pow_mul,sign_sq,one_pow,one_mul]

end Model

end

end GL3LLC.LocalRam
