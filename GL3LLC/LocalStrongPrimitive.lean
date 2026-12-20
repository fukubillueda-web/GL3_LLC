import GL3LLC.LocalUnramLabel
import GL3LLC.ExactUnitCharacters
import GL3LLC.LocalUnramExtension

/-!
# Minimality implies strong primitivity

At depth M−1 every scalar label is realized by a continuous base
character. Its norm pullback would cancel a scalar last layer.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.LocalUnram.Top
open DVR ArtinTraceCharacter
noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : ℕ) (hm : 1 < M)
  (π : Fˣ) (hπ : ord F (π:F) = 1)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

local notation "k" => ResidueField F
local notation "δ" => insert F M hm π hπ

def principal : Multiplicative k →* (R F M)ˣ where
  toFun u := Units.map (red F M).toMonoidHom (unitLift F M hm π hπ u.toAdd)
  map_one' := by
    apply Units.ext
    change red F M (unitLift F M hm π hπ 0) = 1
    rw [unitLift_red,map_zero,add_zero]
  map_mul' u v := by
    apply Units.ext
    change red F M (unitLift F M hm π hπ (u.toAdd+v.toAdd)) =
      red F M (unitLift F M hm π hπ u.toAdd) * red F M (unitLift F M hm π hπ v.toAdd)
    rw [unitLift_red,unitLift_red,unitLift_red,map_add,add_mul,one_mul,mul_add,
      insert_sq F M hm π hπ,mul_one,add_zero]
    abel

theorem principal_inj : Function.Injective (principal F M hm π hπ) := by
  intro u v h
  have hh := congrArg Units.val h
  change red F M (unitLift F M hm π hπ u.toAdd) =
    red F M (unitLift F M hm π hπ v.toAdd) at hh
  rw [unitLift_red,unitLift_red,add_right_inj] at hh
  have hd : δ (u.toAdd-v.toAdd) = 0 := by rw [map_sub,hh,sub_self]
  let x := teichmuller F (u.toAdd-v.toAdd)
  have hval : (scale F M π hπ:F)*(x:F) ∈ lattice F (M:ℤ) := by
    have h' : red F M (scale F M π hπ*x) = red F M 0 := by rw [map_zero]; exact hd
    simpa using (red_eq F M _ _).mp h'
  rw [mem_lattice,ord_mul] at hval
  have hsc : ord F (scale F M π hπ:F) = (((M-1:ℕ):ℤ):WithTop ℤ) := by
    change ord F ((π:F)^(M-1)) = _
    rw [ord_pow,hπ]
    simp
  rw [hsc, show ((M:ℤ):WithTop ℤ) = ↑((M-1:ℕ):ℤ) + (1 : WithTop ℤ) by
    norm_cast; omega] at hval
  have h1 : (x:F) ∈ lattice F 1 := by
    rw [mem_lattice]
    exact (WithTop.add_le_add_iff_left (WithTop.coe_ne_top)).mp hval
  have he := (residueMap_eq_zero_iff F x).mpr h1
  rw [residueMap_teichmuller, sub_eq_zero] at he
  exact Multiplicative.toAdd.injective he

private theorem extend_additive {A B : Type} [CommGroup A] [CommGroup B]
    (f : A →* B) (hf : Function.Injective f) (t : A →* ℂˣ) :
    ∃ e : B →* ℂˣ, ∀ a, e (f a) = t a := by
  letI := CubicResidueData.complexUnitsDivisible
  obtain ⟨w,hw⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive f) (fun _ _ h => hf h) (MonoidHom.toAdditive t)
  exact ⟨MonoidHom.toAdditive.symm w, fun a =>
    congrArg Additive.toMul (DFunLike.congr_fun hw (Additive.ofMul a))⟩

include hψ in
theorem realize (a : kˣ) : ∃ ν, Label F M hm π hπ ψ ν a := by
  let f := principal F M hm π hπ
  let t := pair F M hm π hπ ψ hψ (fun b y : k => b*y) mul_add (a:k)
  obtain ⟨η,hη⟩ := extend_additive (A := Multiplicative k) (B := (R F M)ˣ) f (principal_inj F M hm π hπ) t
  let u := (Units.map (red F M).toMonoidHom).comp (unitGroupMulEquivRingOfIntegers F).toMonoidHom
  have hb : TrivialOnUnits F (M-1+1) (η.comp u) := by
    intro b hb
    have he : u b = 1 := by
      apply Units.ext
      change red F M (unitGroupMulEquivRingOfIntegers F b) = 1
      rw [← map_one (red F M),red_eq]
      rw [mem_unitFiltration_succ_iff_sub_mem_lattice,show M-1+1=M by omega] at hb
      exact hb
    rw [MonoidHom.comp_apply,he,map_one]
  obtain ⟨ν,⟨hv,_⟩,_⟩ := BoundedUnitCharacters.extend F (M-1) π hπ 1 ⟨_,hb⟩
  refine ⟨ν,?_⟩
  intro b x hx
  have hu : u ((unitGroupMulEquivRingOfIntegers F).symm b) = f (Multiplicative.ofAdd x) := by
    apply Units.ext
    change red F M (unitGroupMulEquivRingOfIntegers F ((unitGroupMulEquivRingOfIntegers F).symm b)) =
      red F M (unitLift F M hm π hπ x)
    rw [MulEquiv.apply_symm_apply,hx,unitLift_red]
  rw [hv]
  change η (u _) = _
  rw [hu]
  exact hη (Multiplicative.ofAdd x)

theorem layer_surj (u : (ringOfIntegers F)ˣ)
    (hu : ((unitGroupMulEquivRingOfIntegers F).symm u).val ∈ unitFiltration F (M-1)) :
    ∃ x : k, red F M u = 1 + δ x := by
  rw [show M-1=M-2+1 by omega, mem_unitFiltration_succ_iff_sub_mem_lattice,
    show M-2+1=M-1 by omega] at hu
  let a := scale F M π hπ
  have ha : ord F (a:F) = (((M-1:ℕ):ℤ):WithTop ℤ) := by
    change ord F ((π:F)^(M-1)) = _
    rw [ord_pow,hπ]
    simp
  have h0 : (a:F) ≠ 0 := pow_ne_zero _ π.ne_zero
  let y : ringOfIntegers F := ⟨((u.val:F) - 1) / (a:F), (mem_lattice_zero_iff F).mp (by
    rw [div_mem_lattice_iff F _ _ _ _ ha,add_zero]; exact hu)⟩
  have he : (u.val:ringOfIntegers F) = 1 + a*y := by
    apply Subtype.ext
    change (u.val:F) = 1 + (a:F) * (((u.val:F)-1) / (a:F))
    rw [mul_div_cancel₀ _ h0]
    abel
  refine ⟨residueMap F y,?_⟩
  change red F M u = 1 + put F M π hπ _
  rw [he,map_add,map_one,put_red F M hm]

theorem agree_on_layer (ν μ : ContinuousQuasiChar F)
    (c : kˣ) (hν : Label F M hm π hπ ψ ν c) (hχ : Label F M hm π hπ ψ μ c) :
    (canonicalLocalQuasiCharData F (μ * ν⁻¹)).conductor < M := by
  by_contra! h
  obtain ⟨u,hu,hne⟩ :=
    (canonicalLocalQuasiCharData F (μ * ν⁻¹)).isConductor.exists_ne_one_of_lt
      (r:=M-1) (by omega)
  let a : unitGroup F := ⟨u,unitFiltration_le_unitGroup F _ hu⟩
  let v := unitGroupMulEquivRingOfIntegers F a
  have hv : ((unitGroupMulEquivRingOfIntegers F).symm v).val = u :=
    congrArg Subtype.val ((unitGroupMulEquivRingOfIntegers F).symm_apply_apply a)
  obtain ⟨x,hx⟩ := layer_surj F M hm π hπ v (hv.symm ▸ hu)
  have he := (hχ _ _ hx).trans (hν _ _ hx).symm
  rw [hv] at he
  apply hne
  change μ u * (ν u)⁻¹ = 1
  rw [he,mul_inv_cancel]

theorem residue_equal {a b : (ringOfIntegers F)ˣ}
    (ha : red F M a = red F M b) :
    ((unitGroupMulEquivRingOfIntegers F).symm a).val⁻¹ *
      ((unitGroupMulEquivRingOfIntegers F).symm b).val ∈ unitFiltration F M := by
  let v := (unitGroupMulEquivRingOfIntegers F).symm a
  let w := (unitGroupMulEquivRingOfIntegers F).symm b
  have hh : unitFiltrationQuotientMk F (Nat.zero_le M) v =
      unitFiltrationQuotientMk F (Nat.zero_le M) w :=
    (unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth F _ _ _).mpr ((red_eq F M _ _).mp ha)
  exact (mem_unitFiltrationInside F (Nat.zero_le M) (v⁻¹ * w)).mp (QuotientGroup.eq.mp hh)

include hψ in
theorem label_trivial (ν : ContinuousQuasiChar F) (a : kˣ)
    (ha : Label F M hm π hπ ψ ν a) : QuasiCharTrivialOnUnitFiltration F ν M := by
  intro u hu
  let v : unitGroup F := ⟨u, unitFiltration_le_unitGroup F _ hu⟩
  have hv : red F M (unitGroupMulEquivRingOfIntegers F v) = 1 + δ 0 := by
    rw [map_zero, add_zero, ← map_one (red F M),red_eq]
    rw [show M=M-1+1 by omega,mem_unitFiltration_succ_iff_sub_mem_lattice,
      show M-1+1=M by omega] at hu
    exact hu
  have h := ha _ _ hv
  rw [MulEquiv.symm_apply_apply] at h
  exact h.trans ((pair F M hm π hπ ψ hψ (fun b y : k => b*y) mul_add (a:k)).map_one)

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [Module.Finite F L] [IsGalois F L] (he : ramificationIndex F L = 1)

include hψ he in
theorem base_label (hp : ord L (baseUnit F L π:L) = 1)
    (ν : ContinuousQuasiChar F) (c : kˣ) (hc : Label F M hm π hπ ψ ν c)
    (a : (ResidueField L)ˣ) (ha : (a:ResidueField L) = algebraMap k (ResidueField L) (c:k)) :
    Label L M hm (baseUnit F L π) hp (traceAddCharData F L ψ) ν.compNorm a := by
  intro b x hb
  let u := unitLift L M hm (baseUnit F L π) hp x
  have hv := residue_equal L M (hb.trans (unitLift_red L M hm _ hp x).symm)
  have hv' := label_trivial F M hm π hπ ψ hψ ν c hc _
    (unramified_norm_mem_unitFiltration F L he M hv)
  change ν.compNorm (_⁻¹ * _) = 1 at hv'
  rw [map_mul,map_inv,inv_mul_eq_one] at hv'
  rw [hv',ha]
  exact unitLift_value F M hm π hπ ψ hψ L hp ((trace_conductor F L he ψ).trans hψ) ν c hc x

open RankThree
include hπ hψ he in
theorem nonscalar (hp : ord L (baseUnit F L π:L) = 1)
    (θ : Reg F L) (hθ : Minimal F L θ) (hM : (data F L θ).conductor = M)
    (a : (ResidueField L)ˣ)
    (ha : Label L M hm (baseUnit F L π) hp (traceAddCharData F L ψ) θ.val a) :
    nonscalarResidue k (ResidueField L) a := by
  intro b hb
  have hn : b ≠ 0 := fun heq => a.ne_zero (hb.trans (by rw [heq,map_zero]))
  let c := Units.mk0 b hn
  obtain ⟨ν,hν⟩ := realize F M hm π hπ ψ hψ c
  have hv := base_label F M hm π hπ ψ hψ L he hp ν c hν a hb
  have hlt := agree_on_layer L M hm (baseUnit F L π) hp (traceAddCharData F L ψ)
    ν.compNorm θ.val a hv ha
  have hw : (twisted F L θ ν⁻¹).val = θ.val * (ν.compNorm : ContinuousQuasiChar L)⁻¹ := by
    apply ContinuousMonoidHom.ext
    intro x
    rfl
  have hx := hθ ν⁻¹
  unfold data at hx
  rw [hw] at hx
  exact hlt.not_ge (hM.symm.le.trans hx)

theorem minimal_twist (θ : Reg F L) (hθ : Minimal F L θ) (ν : ContinuousQuasiChar F)
    (hm : (data F L (twisted F L θ ν)).conductor = (data F L θ).conductor) :
    Minimal F L (twisted F L θ ν) := by
  intro μ
  rw [hm,twisted_mul]
  exact hθ _

end
end GL3LLC.LocalUnram.Top
