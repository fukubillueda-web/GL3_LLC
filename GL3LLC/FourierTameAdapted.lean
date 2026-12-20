import GL3LLC.FourierTamePower
import GL3LLC.LaurentAdaptedChange
import GL3LLC.FourierNormBound
import GL3LLC.BoundaryCompositum
import GL3LLC.FourierAdaptedConductor

/-!
# Adapted cubic characters after tame base change

On the closed half-depth layer the nonlinear part of the norm has
depth at least the original Swan parameter. Its contribution to the
phase is the trace of an integral element of the wild cubic. This
gives the field-unit formula at the new depth in either parity.

The argument applies to arbitrary positive m prime to three. In the
Laurent specialization the trace of the logarithmic character agrees
with the logarithmic character on the cover when a is 1 modulo 3.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open ArtinTraceCharacter AutomorphicCubic CompactInducedLine GodementJacquet
open Section17Supercuspidal Section17ClassicalDepth StationaryQuadraticConductor
noncomputable section

section LocalFields

variable (F E T K : Type) [Field F] [Field E] [Field T] [Field K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  [Algebra F K] [ValuativeExtension F K] [Module.Finite F K]
  [Algebra E K] [ValuativeExtension E K] [Module.Finite E K]
  [Algebra T K] [ValuativeExtension T K] [Module.Finite T K]
  [IsScalarTower F E K] [IsScalarTower F T K]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K] in
/-- Degree prime to the residue characteristic implies separability, by
testing the multiplication trace on the identity. -/
theorem prime_to_three_separable (hc : residueCharacteristic E = 3)
    (h : ¬ 3 ∣ Module.finrank E K) : Algebra.IsSeparable E K := by
  by_contra hsep
  have ht := Algebra.trace_algebraMap (R := E) (S := K) 1
  rw [Algebra.trace_eq_zero_of_not_isSeparable hsep, LinearMap.zero_apply,
    nsmul_eq_mul, mul_one] at ht
  have hzero : (Module.finrank E K : ringOfIntegers E) = 0 := Subtype.ext ht.symm
  have hres := congrArg (residueMap E) hzero
  rw [map_zero, map_natCast, CharP.cast_eq_zero_iff (ResidueField E) (residueCharacteristic E),
    hc] at hres
  exact h hres

variable (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (hchar : residueCharacteristic F = 3) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (β : E) (hβ : ord E β = ↑(-(m:ℤ))) (ξ : ContinuousQuasiChar E)
  (hξ : ∀ u ∈ unitFiltration E ((m+1)/2),
    ξ u = ψ.character (Algebra.trace F E (β * ((u : E) - 1))))

omit [Algebra F K] [ValuativeExtension F K] [Module.Finite F K] [IsScalarTower F E K] in
include hdeg hres hchar hψ hm hβ hξ in
/-- The higher terms in the norm have depth at least m. After multiplication
by β they are integral, so their trace in the wild cubic lies in the maximal
ideal. This also works when the multiplication trace vanishes identically. -/
theorem tame_norm_phase [Algebra.IsSeparable E K]
    (a : ℕ) (he : ramificationIndex E K = a)
    (u : Kˣ) (hu : u ∈ unitFiltration K ((a*m+1)/2)) :
    ξ.compNorm u = ψ.character (Algebra.trace F E (Algebra.trace E K
      (algebraMap E K β * ((u : K) - 1)))) := by
  have ha : 0 < a := he ▸ ramificationIndex_pos E K
  have hpos := Nat.mul_pos ha hm
  have hx := unit_displacement_mem K (by omega : 0 < (a*m+1)/2) hu
  obtain ⟨ht, hn⟩ := BoundaryFieldPullback.norm_half_bounds E K a he m hm _ hx
  rw [add_sub_cancel, ← norm_apply, ← coe_normUnits] at hn
  have hm' : normUnits E K u ∈ unitFiltration E ((m+1)/2) := by
    have hh := add_mem_lattice E (lattice_antitone E (by omega) hn) ht
    rw [sub_add_cancel] at hh
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (m+1)/2 ≠ 0)
    rw [hj, mem_unitFiltration_succ_iff_sub_mem_lattice]
    rwa [hj] at hh
  have hb : β ∈ lattice E (-(m:ℤ)) := (mem_lattice E).mpr hβ.ge
  have hi := mul_mem_lattice E hb hn
  rw [neg_add_cancel, mul_sub] at hi
  obtain ⟨π,hπ,_⟩ := exists_uniformizer_and_algebra_adjoin_eq_top_of_residueDegree_eq_one F E hres
  have htr := CubicWildDifferent.trace_integral F E hdeg hres hchar π hπ _ hi
  rw [map_sub] at htr
  have hz := (ψ.trivialOnLattice_iff 1).mpr (by omega) _ htr
  change ξ (normUnits E K u) = _
  rw [hξ _ hm', ← Algebra.smul_def, map_smul, smul_eq_mul]
  have heq := ContinuousAddChar.map_add_eq_mul ψ.character
    (Algebra.trace F E (β * ((normUnits E K u : E) - 1)) -
      Algebra.trace F E (β * Algebra.trace E K ((u : K) - 1)))
    (Algebra.trace F E (β * Algebra.trace E K ((u : K) - 1)))
  rwa [sub_add_cancel, hz, one_mul] at heq

include hdeg hres hchar hψ hm hβ in
/-- Restriction of an adapted cubic line to the field-unit layer, in both
parities. For even m this uses the boundary rule. -/
theorem adapted_field_phase (π : ringOfIntegers E)
    (hπ : (ValuativeRel.valuation E).IsUniformizer (π:E))
    (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
    (htype : Adapted F E hdeg hres π hπ ψ m β ξ I χ) :
    ∀ u ∈ unitFiltration E ((m+1)/2),
      ξ u = ψ.character (Algebra.trace F E (β * ((u : E) - 1))) := by
  obtain ⟨hle,hs,ha⟩ :=
    simple_adapted_restriction F E hdeg hres π hπ m hm ψ hψ hchar β hβ ξ I χ htype
  have hag : Agrees F E hdeg hres π hπ m (χ.comp (Subgroup.inclusion hle)) ξ :=
    fun u hu => (ha u hu).symm
  intro u hu
  rcases Nat.even_or_odd m with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact agrees_even F E hdeg hres π hπ m ψ β _ hs ξ hag j (by omega) (by omega)
      u (unitFiltration_antitone E (by omega) hu)
  exact agrees_deep F E hdeg hres π hπ m ψ β _ hs ξ hag u
    (unitFiltration_antitone E (by omega) hu)

variable (a : ℕ) (ha : ¬ 3 ∣ a) (hT : Module.finrank F T = a)
    (ht : residueDegree F T = 1)

omit [ValuativeExtension F K] [Module.Finite F K] in
include hdeg hres hchar hψ hm hp hβ hξ ha hT in
/-- Adaptedness over a commuting square of local fields. The cubic
extensions may be inseparable. -/
theorem tame_adapted (hK : Module.finrank T K = 3) (hr : residueDegree T K = 1)
    (hd : Module.finrank E K = a) (he : ramificationIndex E K = a)
    (π : ringOfIntegers K) (hπ : (ValuativeRel.valuation K).IsUniformizer (π:K)) :
    letI := prime_to_three_separable F T hchar (by rwa [hT])
    ord K (algebraMap E K β) = ↑(-((a*m : ℕ):ℤ)) ∧
    ∃ (J : Subgroup (Group3 T)) (θ : J →* ℂˣ),
      Adapted T K hK hr π hπ (traceAddCharData F T ψ) (a*m)
        (algebraMap E K β) ξ.compNorm J θ ∧
      IsSupercuspidal (rep J θ) ∧ swanConductor T (rep J θ) = a*m := by
  letI := prime_to_three_separable F T hchar (by rwa [hT])
  letI := prime_to_three_separable E K ((residueCharacteristic_extension_eq F E).trans hchar)
    (by rwa [hd])
  have hψ' := TameHighCoefficient.trace_conductor F T hchar (by rwa [hT]) ψ hψ
  have hchar' := (residueCharacteristic_extension_eq F T).trans hchar
  have hm' := Nat.mul_pos (show 0 < a from he ▸ ramificationIndex_pos E K) hm
  have hp' : ¬ 3 ∣ a*m := mt Nat.prime_three.dvd_mul.mp (not_or.mpr ⟨ha,hp⟩)
  have ho : ord K (algebraMap E K β) = ↑(-((a*m : ℕ):ℤ)) := by
    rw [ord_algebraMap, hβ, he, ← WithTop.coe_nsmul]
    simp
  have hphase : ∀ u ∈ unitFiltration K ((a*m+1)/2),
      ξ.compNorm u = (traceAddCharData F T ψ).character
        (Algebra.trace T K (algebraMap E K β * ((u:K) - 1))) := by
    intro u hu
    rw [tame_norm_phase F E K hdeg hres hchar ψ hψ m hm β hβ ξ hξ a he u hu,
      traceAddCharData_apply, BoundaryCompositum.trace_commute F E T K]
  obtain ⟨J,θ,hθ⟩ := adapted_of_phase T K hK hr π hπ (a*m) hm' hp'
    _ hψ' hchar' _ ho ξ.compNorm hphase
  have hi : IsInduced J θ (rep J θ) := ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩
  have hs := adapted_supercuspidal T K hK hr π hπ (a*m) hm' hp'
    _ hψ' hchar' _ ho ξ.compNorm J θ hθ _ hi
  exact ⟨ho,J,θ,hθ,hs,model_swan T K hK hr π hπ _ hψ' (a*m) hm'
    _ ho ξ.compNorm J θ hθ _ hi hs hchar' hp'⟩

open scoped TensorProduct in
include hdeg hres hchar hψ hm hp hβ ha hT ht in
/-- The tensor product is a local field carrying the pulled-back adapted
model. The tensor identification keeps both original embeddings. -/
theorem exists_tame_adapted (π : ringOfIntegers E)
    (hπ : (ValuativeRel.valuation E).IsUniformizer (π:E))
    (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
    (htype : Adapted F E hdeg hres π hπ ψ m β ξ I χ) :
    letI := prime_to_three_separable F T hchar (by rwa [hT])
    IsField (E ⊗[F] T) ∧
    ∃ (K : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
      (_ : IsNonarchimedeanLocalField K) (_ : Algebra F K) (_ : Algebra E K) (_ : Algebra T K)
      (_ : ValuativeExtension F K) (_ : ValuativeExtension E K) (_ : ValuativeExtension T K)
      (_ : Module.Finite F K) (_ : Module.Finite E K) (_ : Module.Finite T K)
      (_ : IsScalarTower F E K) (_ : IsScalarTower F T K),
      (∃ e : E ⊗[F] T ≃ₐ[E] K, ∀ x y,
        e (x ⊗ₜ[F] y) = algebraMap E K x * algebraMap T K y) ∧
      Module.finrank E K = a ∧ ramificationIndex E K = a ∧
      residueDegree E K = 1 ∧ Algebra.IsSeparable E K ∧
      ord K (algebraMap E K β) = ↑(-((a*m : ℕ):ℤ)) ∧
      ∃ (hK : Module.finrank T K = 3) (hr : residueDegree T K = 1)
        (p : ringOfIntegers K) (h : (ValuativeRel.valuation K).IsUniformizer (p:K))
        (J : Subgroup (Group3 T)) (θ : J →* ℂˣ),
        Adapted T K hK hr p h (traceAddCharData F T ψ) (a*m) (algebraMap E K β) ξ.compNorm J θ ∧
        IsSupercuspidal (rep J θ) ∧ swanConductor T (rep J θ) = a*m := by
  have ht' : ¬ 3 ∣ Module.finrank F T := by rwa [hT]
  letI := prime_to_three_separable F T hchar ht'
  obtain ⟨L,fl,vl,tl,ll,fL,eL,tL,vf,ve,vt,mf,me,mt,se,st,hK,hr,hd,he⟩ :=
    BoundaryCompositum.exists_compositum F E T hdeg hres ht'
  have hcop : (Module.finrank F E).Coprime (Module.finrank F T) := by
    rw [hdeg]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr ht'
  have hram := finrank_eq_ramificationIndex_mul_residueDegree F T
  rw [ht, mul_one] at hram
  have hd' := hd.trans hT
  have he' := he.trans (hram.symm.trans hT)
  have hres' : residueDegree E L = 1 := by
    have h := finrank_eq_ramificationIndex_mul_residueDegree E L
    rw [← he'] at hd'
    exact Nat.eq_of_mul_eq_mul_left (ramificationIndex_pos E L)
      (h.symm.trans (hd'.trans (Nat.mul_one _).symm))
  obtain ⟨p,h,_⟩ := exists_uniformizer_and_algebra_adjoin_eq_top_of_residueDegree_eq_one T L hr
  have hphase := adapted_field_phase F E hdeg hres hchar ψ hψ m hm β hβ ξ π hπ I χ htype
  obtain ⟨ho,hh⟩ :=
    tame_adapted F E T L hdeg hres hchar ψ hψ m hm hp β hβ ξ hphase a ha hT hK hr hd' he' p h
  exact ⟨BoundaryCompositum.tensor_isField F E T hdeg ht',
    L,fl,vl,tl,ll,fL,eL,tL,vf,ve,vt,mf,me,mt,se,st,
    BoundaryCompositum.exists_tensor_equiv F E T L hcop hd, hd', he', hres',
    prime_to_three_separable E L ((residueCharacteristic_extension_eq F E).trans hchar)
      (by rwa [hd]), ho, hK, hr, p, h, hh⟩

end LocalFields

namespace TamePower

open LaurentEmbedding LaurentEmbedding.Extension WittPolar

variable {k : Type} [Field k] [Finite k] [CharP k 3] (a : ℕ) (ha : 0 < a)
    (hmod : a ≡ 1 [MOD 3])
    (T U V : k⸨X⸩) (hT : 0 < T.order) (hU : 0 < U.order) (hV : 0 < V.order)
    (h3 : T.order = 3) (hu : U.order = (a : ℤ)) (hv : V.order = 3)
    (hcomm : ∀ x, embed U hU (embed T hT x) = embed V hV (embed (param k a) (positive k a ha) x))

local notation "F₀" => k⸨X⸩
local notation "E₀" => Extension T hT
local notation "F₁" => FieldExt k a ha
local notation "E₁" => Extension U hU

omit [CharP k 3] [Finite k] in
include hcomm in
/-- The two substitutions give the same iterated multiplication trace. -/
theorem trace_commute (x : k⸨X⸩) :
    Algebra.trace F₀ E₀ (Algebra.trace F₀ (Extension U hU) (identify U hU x)) =
    Algebra.trace F₀ F₁ (Algebra.trace F₀ (Extension V hV) (identify V hV x)) := by
  letI : Algebra E₀ E₁ := Extension.algebra U hU
  letI : Algebra F₁ E₁ := Extension.algebra V hV
  letI : Module.Finite E₀ E₁ := Extension.finite U hU
  letI : Module.Finite F₁ E₁ := Extension.finite V hV
  letI : Algebra F₀ E₁ := ((embed U hU).toRingHom.comp (embed T hT).toRingHom).toAlgebra
  letI : IsScalarTower F₀ E₀ E₁ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower F₀ F₁ E₁ := IsScalarTower.of_algebraMap_eq hcomm
  exact BoundaryCompositum.trace_commute F₀ E₀ F₁ E₁ (identify U hU x)

variable (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (B : k⸨X⸩) (hB : ord k⸨X⸩ B = ↑(-(m : ℤ))) (ξ : ContinuousQuasiChar k⸨X⸩)

omit [CharP k 3] in
include hu hB in
theorem beta_order :
    ord k⸨X⸩ (embed U hU B) = ↑(-((a*m : ℕ) : ℤ)) := by
  have hn := (ord_ne_top_iff _).mp (show ord k⸨X⸩ B ≠ ⊤ by rw [hB]; simp)
  rw [ord_laurent hn, WithTop.coe_eq_coe] at hB
  rw [ord_laurent ((map_ne_zero (embed U hU)).mpr hn), embed_order, hu, hB, mul_neg,
    Nat.cast_mul]

include hmod h3 hu hv hcomm hm hB

/-- Norm pullback satisfies the field-unit rule at the new half depth.
No separability of either cubic substitution is required. -/
theorem unit_rule (hξ : UnitRule m T B ξ) :
    UnitRule (a*m) V (embed U hU B) (normLine U hU ξ) := by
  apply (unitRule_iff V hV hv _ _ _).mpr
  intro u hu'
  letI : Algebra E₀ E₁ := Extension.algebra U hU
  letI : ValuativeExtension E₀ E₁ := Extension.extendsValuation U hU
  letI : Module.Finite E₀ E₁ := Extension.finite U hU
  letI : Algebra.IsSeparable E₀ E₁ :=
    separable_of_tame U hU a hu (by unfold Nat.ModEq at hmod; omega)
  have hr : ramificationIndex E₀ E₁ = a := by
    have h := Extension.ramification U hU
    rw [hu,Int.toNat_natCast] at h
    exact h
  have ht := tame_norm_phase F₀ E₀ E₁ (cubic_degree T hT h3) (Extension.residue T hT)
    (ringChar.eq _ 3) (laurentPsi k) (laurentPsi_conductor k) m hm (identify T hT B) hB ξ
    ((unitRule_iff T hT h3 m B ξ).mp hξ) a hr u hu'
  let z := embed U hU B * ((identify V hV).symm u.val - 1)
  change normLine U hU ξ u = (laurentPsi k).character
    (Algebra.trace F₀ E₀ (Algebra.trace F₀ E₁ (identify U hU z))) at ht
  rw [trace_commute a ha T U V hT hU hV hcomm] at ht
  letI := separable_of_modEq k a ha hmod
  rw [← traceAddCharData_apply, trace_psi k a ha hmod] at ht
  exact ht

include hp in
/-- Actual adapted compact induction of the prescribed Swan conductor on
the covering field, with its own cubic substitution and uniformizer basis. -/
theorem adapted_of_rule (hξ : UnitRule m T B ξ) :
    ∃ (J : Subgroup (Group3 k⸨X⸩)) (θ : J →* ℂˣ),
      CubicAdapted V hV hv (a*m) (embed U hU B) (normLine U hU ξ) J θ ∧
      IsSupercuspidal (rep J θ) ∧ swanConductor k⸨X⸩ (rep J θ) = a*m := by
  have hpa : ¬ 3 ∣ a := by unfold Nat.ModEq at hmod; omega
  exact adapted_of_unitRule V hV hv (a*m) _ _ (Nat.mul_pos ha hm)
    (mt Nat.prime_three.dvd_mul.mp (not_or.mpr ⟨hpa,hp⟩)) (beta_order a U hU hu m B hB)
    (unit_rule a ha hmod T U V hT hU hV h3 hu hv hcomm m hm B hB ξ hξ)

include hp in
theorem adapted (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
    (htype : CubicAdapted T hT h3 m B ξ I χ) :
    ∃ (J : Subgroup (Group3 k⸨X⸩)) (θ : J →* ℂˣ),
      CubicAdapted V hV hv (a*m) (embed U hU B) (normLine U hU ξ) J θ ∧
      IsSupercuspidal (rep J θ) ∧ swanConductor k⸨X⸩ (rep J θ) = a*m :=
  adapted_of_rule a ha hmod T U V hT hU hV h3 hu hv hcomm m hm hp B hB ξ
    (unitRule_of_adapted T hT h3 m B ξ hm hB I χ htype)

end TamePower
end
end GL3LLC.Fourier
