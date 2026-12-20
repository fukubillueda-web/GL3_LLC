import GL3LLC.BlockParabolics
import GL3LLC.NormalizedInduction
import GL3LLC.SegmentOrder
import GL3LLC.SmallRankInputs

/-!
# Normalized induction in total dimension three

The two maximal parabolics have a single factor of rank two. Tensoring
that space with a character line identifies the tensor product with the
same space. The Borel case has a one-dimensional inducing space.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open GodementJacquet

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem segmentMap_scalar (b : WBlock F) :
    (segmentMap F b).Scalar b.parameter.det := by
  cases b with
  | line χ m => exact special_det χ m
  | two r =>
    change (RankTwo.ll F r).Scalar (ofTwo r).det
    rw [ofTwo_det]
    exact (RankTwo.ll_spec F).1 r
  | three r =>
    change (ll₃ F r).Scalar (ofThree r).det
    rw [ofThree_det]
    exact ll₃_scalar r

theorem ABlock.exists_scalar (b : ABlock F) : ∃ ω, b.Scalar ω := by
  obtain ⟨r,rfl⟩ := (segmentMap F).surjective b
  exact ⟨_,segmentMap_scalar r⟩

theorem ABlock.omega_spec (b : ABlock F) : b.Scalar b.omega := by
  obtain ⟨ω,h⟩ := b.exists_scalar
  rw [h.omega_eq]
  exact h

@[simp] theorem omega_line (χ : ContinuousQuasiChar F) (m : ℕ) :
    ABlock.omega (.line χ m) = χ ^ (m+1) :=
  ABlock.omega_spec (.line χ m)

def chars (χ η ξ : ContinuousQuasiChar F) (d : Fˣ × Fˣ × Fˣ) : Module.End ℂ ℂ :=
  (halfBorel d * (χ d.1 : ℂ) * (η d.2.1 : ℂ) * (ξ d.2.2 : ℂ)) • LinearMap.id

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def pair21 (ρ : Representation ℂ (RankTwo.Group2 F) V) (χ : ContinuousQuasiChar F)
    (d : RankTwo.Group2 F × Fˣ) : Module.End ℂ V :=
  (half21 d * (χ d.2 : ℂ)) • ρ d.1

def pair12 (χ : ContinuousQuasiChar F) (ρ : Representation ℂ (RankTwo.Group2 F) V)
    (d : Fˣ × RankTwo.Group2 F) : Module.End ℂ V :=
  (half12 d * (χ d.1 : ℂ)) • ρ d.2

variable {a : IrrClass F} {χ η ξ : ContinuousQuasiChar F}
  {ρ : Representation ℂ (RankTwo.Group2 F) V}

theorem chars_scalar (h : IndQuotient borel (chars χ η ξ) a) :
    a.Scalar (χ * η * ξ) := by
  apply h.scalar
  intro t
  exact ⟨(t,t,t),borel_scalar t,fun v => by simp [chars]⟩

theorem chars_twist (h : IndQuotient borel (chars χ η ξ) a) (ν : ContinuousQuasiChar F) :
    IndQuotient borel (chars (χ * ν) (η * ν) (ξ * ν)) (a.twist ν) := by
  apply h.twist ν (LinearEquiv.refl ℂ ℂ)
  intro d p hp v
  rw [borel_det hp]
  simp [chars]
  ring

def ScalarTwo (ρ : Representation ℂ (RankTwo.Group2 F) V) (ω : ContinuousQuasiChar F) : Prop :=
  ∀ (t : Fˣ) (v : V), ρ (Units.map (algebraMap F (RankTwo.Mat F)).toMonoidHom t) v = (ω t : ℂ) • v

theorem pair21_scalar (h : IndQuotient upper21 (pair21 ρ χ) a) (hρ : ScalarTwo ρ η) :
    a.Scalar (η * χ) := by
  apply h.scalar
  intro t
  refine ⟨_,upper21_scalar t,fun v => ?_⟩
  rw [pair21,half21_scalar,LinearMap.smul_apply,hρ t v,smul_smul]
  simp [mul_comm]

theorem pair12_scalar (h : IndQuotient upper12 (pair12 χ ρ) a) (hρ : ScalarTwo ρ η) :
    a.Scalar (χ * η) := by
  apply h.scalar
  intro t
  refine ⟨_,upper12_scalar t,fun v => ?_⟩
  rw [pair12,half12_scalar,LinearMap.smul_apply,hρ t v,smul_smul]
  simp

theorem pair21_twist (h : IndQuotient upper21 (pair21 ρ χ) a) (ν : ContinuousQuasiChar F) :
    IndQuotient upper21 (pair21 (RankTwo.twistRep ρ ν) (χ * ν)) (a.twist ν) := by
  apply h.twist ν (LinearEquiv.refl ℂ V)
  intro d p hp v
  rw [upper21_det hp]
  simp only [LinearEquiv.refl_apply,pair21,LinearMap.smul_apply,RankTwo.twistRep_apply,
    map_mul,ContinuousMonoidHom.mul_apply,Units.val_mul,smul_smul]
  congr 1
  ring

theorem pair12_twist (h : IndQuotient upper12 (pair12 χ ρ) a) (ν : ContinuousQuasiChar F) :
    IndQuotient upper12 (pair12 (χ * ν) (RankTwo.twistRep ρ ν)) (a.twist ν) := by
  apply h.twist ν (LinearEquiv.refl ℂ V)
  intro d p hp v
  rw [upper12_det hp]
  simp only [LinearEquiv.refl_apply,pair12,LinearMap.smul_apply,RankTwo.twistRep_apply,
    map_mul,ContinuousMonoidHom.mul_apply,Units.val_mul,smul_smul]
  congr 1
  ring

end
end GL3LLC.Full
