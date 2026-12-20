import GL3LLC.LocalUnramTorus

/-!
# Last determinant and exact characters on the last base layer
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Top
noncomputable section
open DVR

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : ℕ) (hm : 1 < M)
  (π : Fˣ) (hπ : ord F (π:F) = 1)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

local notation "k" => ResidueField F
local notation "δ" => Top.insert F M hm π hπ
local notation "e" => character F M hm π hπ ψ

theorem insert_sq (x y : k) : δ x * δ y = 0 := by
  rw [mul_insert F M hm π hπ,residue_insert F M hm π hπ,zero_mul,map_zero]

set_option maxHeartbeats 600000 in
theorem det_shift (u : Matrix3 k) :
    (matrixShift F M hm π hπ u).val.det = 1 + δ u.trace := by
  change (1 + u.map δ).det = _
  simp [Matrix.det_fin_three,Matrix.trace,Fin.sum_univ_succ,
    add_mul,mul_add,insert_sq F M hm π hπ]
  ring

set_option maxHeartbeats 600000 in
include hψ in
theorem label (ν : ContinuousQuasiChar F)
    (hν : (canonicalLocalQuasiCharData F ν).conductor = M) :
    ∃ c : kˣ, ∀ (u : (ringOfIntegers F)ˣ) (x : k),
      red F M u = 1 + δ x →
      ν ((unitGroupMulEquivRingOfIntegers F).symm u).val = e (c*x) := by
  let χ := canonicalLocalQuasiCharData F ν
  have hc : χ.conductor = M := hν
  have hr : IsLamprechtStationaryDepth χ.conductor (M-1) := ⟨by omega,by omega,by omega⟩
  have hp : ord F ((π^M:Fˣ):F) = (((M:ℤ)+ψ.conductor:ℤ):WithTop ℤ) := by
    rw [Units.val_pow_eq_pow_val,ord_pow,hπ,hψ]; simp
  obtain ⟨c,hs⟩ := latticeQuotientMk_surjective F (sub_le_sub_left hr.int_le_conductor (M:ℤ))
    (stationaryNumeratorClass F χ ψ M hr (π^M) hp)
  have ho := stationaryNumeratorClass_representative_ord F χ ψ M hr (π^M) hp c hs
  conv_rhs at ho => rw [hc,sub_self]
  let a : ringOfIntegers F := ⟨c,(mem_lattice_zero_iff F).mp (by rw [mem_lattice,ho])⟩
  have ha : residueMap F a ≠ 0 := by
    rw [Ne,residueMap_eq_zero_iff,mem_lattice]
    change ¬ _ ≤ ord F (c:F)
    rw [ho]
    simp
  refine ⟨Units.mk0 _ ha, ?_⟩
  intro u x hu
  let b := teichmuller F x
  let z := scale F M π hπ * b
  have hz : (z:F) ∈ lattice F ((M:ℤ)-1) := by
    have hb : (b:F) ∈ lattice F 0 := (mem_lattice_zero_iff F).mpr b.property
    change (scale F M π hπ:F)*(b:F) ∈ _
    simpa only [add_zero] using mul_mem_lattice F (scale_mem F M hm π hπ) hb
  have hd : ((u.val:F)-1) - (z:F) ∈ lattice F (M:ℤ) := by
    have he : red F M (u.val-1) = red F M z := by rw [map_sub,map_one,hu,add_sub_cancel_left];rfl
    exact (red_eq F M _ _).mp he
  have hd' := add_mem_lattice F (lattice_antitone F (show (M:ℤ)-1 ≤ M by omega) hd) hz
  rw [sub_add_cancel,show (M:ℤ)-1 = ((M-1:ℕ):ℤ) by omega] at hd'
  have hw := stationaryNumeratorClass_linearization F χ ψ M hr (π^M) hp c hs ⟨_,hd'⟩
  have hu' : ((positiveUnitOfLattice F hr.pos ⟨_,hd'⟩):Fˣ) =
      ((unitGroupMulEquivRingOfIntegers F).symm u).val := by
    apply Units.ext
    rw [coe_positiveUnitOfLattice]
    change 1+((u.val:F)-1) = (u.val:F)
    abel
  rw [hu',Units.val_pow_eq_pow_val] at hw
  refine hw.trans ?_
  have he := additive_red F M π hπ ψ hψ (a*(u.val-1))
  rw [map_mul,map_sub,map_one,hu,add_sub_cancel_left,mul_insert F M hm π hπ,residue_red] at he
  exact he.symm

def Label (ν : ContinuousQuasiChar F) (c : kˣ) : Prop :=
  ∀ (u : (ringOfIntegers F)ˣ) (x : k),
      red F M u = 1 + δ x →
      ν ((unitGroupMulEquivRingOfIntegers F).symm u).val = e (c*x)

def unitLift (x : k) : (ringOfIntegers F)ˣ :=
  let z : ringOfIntegers F := 1 + scale F M π hπ * teichmuller F x
  let h : IsUnit z := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change residueMap F z ≠ 0
    have hs : residueMap F (scale F M π hπ) = 0 :=
      (residueMap_eq_zero_iff F _).mpr
        (lattice_antitone F (show 1 ≤ (M:ℤ)-1 from by exact le_sub_iff_add_le.mpr (by exact_mod_cast hm)) (scale_mem F M hm π hπ))
    dsimp only [z]
    rw [map_add,map_one,map_mul,hs,zero_mul,add_zero]
    exact one_ne_zero
  h.unit

theorem unitLift_red (x : k) : red F M (unitLift F M hm π hπ x) = 1 + δ x := by
  change red F M (1 + scale F M π hπ * teichmuller F x) = _
  rw [map_add,map_one]
  rfl

include hψ in
theorem inflated_matrix (ν : ContinuousQuasiChar F) (c : kˣ) (hc : Label F M hm π hπ ψ ν c) (f : GM F M → ℂ)
    (h : ∀ (g : GM F M) (x : Matrix3 k) (v : (ringOfIntegers F)ˣ),
      red F M v = (matrixShift F M hm π hπ x).val.det →
      f (g * matrixShift F M hm π hπ x) =
        (ν ((unitGroupMulEquivRingOfIntegers F).symm v).val:ℂ)⁻¹ * f g) :
    ∀ g u, f (g * matrixShift F M hm π hπ u) =
      ((matrixLayer F M hm π hπ ψ hψ).pair ((c:k) • (1:Matrix3 k))
        (Multiplicative.ofAdd u):ℂ)⁻¹ * f g := by
  intro g u
  rw [h g u (unitLift F M hm π hπ u.trace) (by
    rw [det_shift F M hm π hπ,unitLift_red F M hm π hπ]),
    hc _ _ (unitLift_red F M hm π hπ u.trace)]
  change _ = (e (((c:k) • (1:Matrix3 k)) * u).trace:ℂ)⁻¹ * f g
  rw [Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul]

open LocalWeil ArtinTraceCharacter

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]

set_option maxHeartbeats 800000 in
theorem unitLift_norm (hp : ord L (baseUnit F L π:L) = 1) (u : ResidueField L) :
    red F M (integralNorm F L (unitLift L M hm (baseUnit F L π) hp u)) =
      1 + δ (residueMap F (integralTrace F L (teichmuller L u))) := by
  letI := ringOfIntegers_moduleFinite F L
  letI : Module.Free (ringOfIntegers F) (ringOfIntegers L) :=
    Module.free_of_finite_type_torsion_free'
  letI := ringOfIntegers_isIntegralClosure F L
  let a := scale F M π hπ
  let x := teichmuller L u
  obtain ⟨r,hr⟩ := Algebra.norm_one_add_smul a x
  rw [← Algebra.intNorm_eq_norm, ← Algebra.intTrace_eq_trace] at hr
  change integralNorm F L (1 + a • x) = 1 + integralTrace F L x * a + r * a^2 at hr
  have hv : (unitLift L M hm (baseUnit F L π) hp u : ringOfIntegers L) = 1 + a • x := by
    rw [Algebra.smul_def]
    change 1 + uniformizer L _ hp ^ (M-1) * x =
      1 + algebraMap (ringOfIntegers F) (ringOfIntegers L)
        (uniformizer F π hπ ^ (M-1)) * x
    rw [map_pow]
    rfl
  have hs : red F M a = δ 1 := by
    change red F M a = put F M π hπ _
    rw [put,map_one,mul_one]
  have ht : red F M (integralTrace F L x * a) = δ (residueMap F (integralTrace F L x)) := by
    rw [mul_comm]
    exact (put_red F M hm π hπ _).symm
  rw [hv,hr,map_add,map_add,map_one,ht,map_mul,map_pow,hs,pow_two,insert_sq F M hm π hπ,
    mul_zero,add_zero]

set_option maxHeartbeats 800000 in
include hψ in
theorem unitLift_value [IsGalois F L] (hp : ord L (baseUnit F L π:L) = 1)
    (hφ : (traceAddCharData F L ψ).conductor = 0)
    (ν : ContinuousQuasiChar F) (c : kˣ) (hc : Label F M hm π hπ ψ ν c)
    (u : ResidueField L) :
    ν.compNorm ((unitGroupMulEquivRingOfIntegers L).symm
      (unitLift L M hm (baseUnit F L π) hp u)).val =
    character L M hm (baseUnit F L π) hp (traceAddCharData F L ψ)
      (algebraMap k (ResidueField L) (c:k) * u) := by
  letI := ringOfIntegers_moduleFinite F L
  letI := ringOfIntegers_isIntegralClosure F L
  let v := unitLift L M hm (baseUnit F L π) hp u
  let b := Units.map (Algebra.intNorm (ringOfIntegers F) (ringOfIntegers L)) v
  have hv : Units.map (Algebra.norm F) ((unitGroupMulEquivRingOfIntegers L).symm v).val =
      ((unitGroupMulEquivRingOfIntegers F).symm b).val := by
    apply Units.ext
    exact (coe_integralNorm F L v).symm
  let a := teichmuller F (c:k)
  let x := teichmuller L u
  have he : algebraMap k (ResidueField L) (c:k) * u =
      residueMap L (algebraMap (ringOfIntegers F) (ringOfIntegers L) a * x) := by
    have hb : algebraMap k (ResidueField L) (residueMap F a) =
        residueMap L (algebraMap (ringOfIntegers F) (ringOfIntegers L) a) :=
      Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
        (ValuativeRel.valuation F) (ValuativeRel.valuation L) a
    rw [map_mul,← hb,residueMap_teichmuller,residueMap_teichmuller]
  rw [ContinuousQuasiChar.compNorm_apply, hv, hc b _ (unitLift_norm F M hm π hπ L hp u),
    he,character_red L M hm _ hp _ hφ,traceAddCharData_apply]
  conv_lhs => rw [← residueMap_teichmuller F (c:k),← map_mul,character_red F M hm π hπ ψ hψ]
  change ψ.character ((a:F) * (integralTrace F L x:F) / (π:F)) =
    ψ.character (Algebra.trace F L (algebraMap F L (a:F) * (x:L) / algebraMap F L (π:F)))
  apply congrArg ψ.character
  rw [coe_integralTrace,div_eq_mul_inv,div_eq_mul_inv,← map_inv₀,mul_comm _ (algebraMap F L _),
    ← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact mul_comm _ _

theorem low_trivial (χ : LocalQuasiCharData F) (h : χ.conductor < M) (u : k) :
    χ.character ((unitGroupMulEquivRingOfIntegers F).symm (unitLift F M hm π hπ u)).val = 1 := by
  apply χ.isConductor.trivial
  apply unitFiltration_antitone F (show χ.conductor ≤ M-1 by omega)
  rw [show M-1 = (M-2)+1 by omega,mem_unitFiltration_succ_iff_sub_mem_lattice]
  change 1 + ((scale F M π hπ:F) * (teichmuller F u:F)) - 1 ∈ _
  rw [add_sub_cancel_left,show ((M-2+1:ℕ):ℤ) = (M:ℤ)-1 by omega]
  have hu : (teichmuller F u:F) ∈ lattice F 0 :=
    (mem_lattice_zero_iff F).mpr (teichmuller F u).property
  simpa only [add_zero] using mul_mem_lattice F (scale_mem F M hm π hπ) hu

end
end GL3LLC.LocalUnram.Top

