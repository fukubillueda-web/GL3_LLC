import GL3LLC.LocalJordan
import GL3LLC.LocalUnramCharacters

/-!
# The scalar classes at conductor one

Reduce the two actual quotients, identify the three scalar trace phases,
and transport the finite-field Green values to the matrix sum.
-/
open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Residue

open DVR
open scoped Classical
noncomputable section

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (χ : LocalQuasiCharData L) (hm : χ.conductor = 1)

local notation "k" => ResidueField F
local notation "l" => ResidueField L
local notation "m" => LocalQuasiCharData.conductor χ

open ArtinTraceCharacter

def rho (M : ℕ) (hM : M = 1) : R F M ≃+* k :=
  Ideal.quotEquivOfEq (by rw [hM,pow_one] :
    (IsLocalRing.maximalIdeal (ringOfIntegers F))^M = IsLocalRing.maximalIdeal (ringOfIntegers F))

theorem rho_red (M : ℕ) (hM : M = 1) (a : ringOfIntegers F) :
    rho F M hM (red F M a) = residueMap F a :=
  Ideal.quotEquivOfEq_mk _ _

def matrix (M : ℕ) (hM : M = 1) : GM F M ≃* Jordan.GLk k :=
  Units.mapEquiv (rho F M hM).mapMatrix.toMulEquiv

theorem trace_matrix (M : ℕ) (hM : M = 1) (g : GM F M) :
    (matrix F M hM g).val.trace = rho F M hM g.val.trace := by
  simp only [Matrix.trace_fin_three,map_add]
  rfl

def unitLift (a : kˣ) : (ringOfIntegers F)ˣ :=
  ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (show residueMap F (teichmuller F (a:k)) ≠ 0 by rw [residueMap_teichmuller]; exact a.ne_zero)).unit

def extend (a : kˣ) : (ringOfIntegers L)ˣ :=
  Units.map (algebraMap (ringOfIntegers F) (ringOfIntegers L)).toMonoidHom (unitLift F a)

def w (a : kˣ) : Torus L χ :=
  unitFiltrationQuotientMk L (Nat.zero_le m)
    ((unitGroupMulEquivRingOfIntegers L).symm (extend F L a))

omit [Module.Finite F L] [IsGalois F L] in
theorem w_coord (a : kˣ) :
    Top.coordinate L χ (w F L χ a) =
      red L m (algebraMap (ringOfIntegers F) (ringOfIntegers L) (teichmuller F (a:k))) := by
  rw [w,Top.coordinate_mk,MulEquiv.apply_symm_apply]
  rfl

def r (hm : m = 1) (t : Torus L χ) : l := rho L m hm (Top.coordinate L χ t)

omit [Module.Finite F L] in
theorem r_w (a : kˣ) : r L χ hm (w F L χ a) = algebraMap k l (a:k) := by
  rw [r,w_coord,rho_red]
  exact (IsLocalRing.ResidueField.algebraMap_residue (teichmuller F (a:k))).symm.trans
    (congrArg (algebraMap k l) (residueMap_teichmuller F _))

theorem r_inj : Function.Injective (r L χ hm) := by
  intro s t h
  have h' := (rho L m hm).injective h
  obtain ⟨u,rfl⟩ := unitFiltrationQuotientMk_surjective L (Nat.zero_le m) s
  obtain ⟨v,rfl⟩ := unitFiltrationQuotientMk_surjective L (Nat.zero_le m) t
  rw [Top.coordinate_mk,Top.coordinate_mk,red_eq] at h'
  rw [unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth]
  exact h'

theorem r_ne (t : Torus L χ) : r L χ hm t ≠ 0 := by
  obtain ⟨u,rfl⟩ := unitFiltrationQuotientMk_surjective L (Nat.zero_le m) t
  rw [r,Top.coordinate_mk,rho_red]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (unitGroupMulEquivRingOfIntegers L u).isUnit

omit [Module.Finite F L] in
include hm in
theorem w_inj : Function.Injective (w F L χ) := by
  intro a b h
  have h' := congrArg (r L χ hm) h
  rw [r_w,r_w] at h'
  exact Units.ext ((algebraMap k l).injective h')

def z (t : Torus L χ) : kˣ :=
  if h : ∃ a, w F L χ a = t then h.choose else 1

omit [Module.Finite F L] in
include hm in
theorem z_w (a : kˣ) : z F L χ (w F L χ a) = a := by
  have h : ∃ b, w F L χ b = w F L χ a := ⟨a,rfl⟩
  rw [z,dif_pos h]
  exact w_inj F L χ hm h.choose_spec

omit [Module.Finite F L] in
theorem w_z (t : Torus L χ) (ht : ¬nonscalarResidue k l (r L χ hm t)) :
    w F L χ (z F L χ t) = t := by
  unfold nonscalarResidue at ht
  push Not at ht
  obtain ⟨a,ha⟩ := ht
  have hn : a ≠ 0 := fun he => r_ne L χ hm t (ha.trans (by rw [he,map_zero]))
  have h : ∃ b, w F L χ b = t :=
    ⟨Units.mk0 a hn, r_inj L χ hm ((r_w F L χ hm _).trans ha.symm)⟩
  rw [z,dif_pos h]
  exact h.choose_spec

variable (hdeg : Module.finrank F L = 3) (he : ramificationIndex F L = 1)
    (π : Fˣ) (hπ : ord F (π:F) = 1)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

local notation "P₀" => matrixPhase F m π ψ 0
local notation "p₀" => torusPhase L χ (traceAddCharData F L ψ)
  (denominator F L he π hπ χ ψ hψ)

set_option maxHeartbeats 700000 in
include hdeg in
theorem scalar_phase (a : kˣ) (g : GM F m)
    (h : (matrix F m hm g).val.trace = 3 * (a:k)) :
    P₀ g = p₀ (w F L χ a) := by
  have hπ' : ord L (baseUnit F L π:L) = 1 := by
    change ord L (algebraMap F L (π:F)) = 1
    rw [ord_algebraMap,he,one_nsmul,hπ]
  have hψ' := (trace_conductor F L he ψ).trans hψ
  have ht : g.val.trace = red F m (3 * teichmuller F (a:k)) := by
    apply (rho F m hm).injective
    rw [← trace_matrix,rho_red,map_mul,map_ofNat,residueMap_teichmuller,h]
  have hv : P₀ g = (Top.additive F m π ψ g.val.trace:ℂ) := by
    simp only [matrixPhase,Top.additive,lift,pow_zero,one_mul]
  rw [hv,ht,Top.additive_red F m π hπ ψ hψ,
    Top.torus_coordinate L χ _ hπ' _ hψ' _ rfl,
    w_coord,Top.additive_red L m _ hπ' _ hψ',traceAddCharData_apply]
  apply congrArg (fun y : F => (ψ.character y:ℂ))
  let x := teichmuller F (a:k)
  change (((3 * x:ringOfIntegers F):F) / (π:F)^m) =
    Algebra.trace F L (algebraMap F L (x:F) / algebraMap F L (π:F)^m)
  rw [← map_pow,← map_div₀,Algebra.trace_algebraMap,hdeg,nsmul_eq_mul]
  have hthree : ((3:ringOfIntegers F):F) = 3 := map_ofNat (ringOfIntegers F).subtype 3
  push_cast
  rw [hthree]
  ring

local instance baseFin : Fintype k := residueFieldFintype F

def offElliptic (hm : m = 1) (f : GM F m → ℂ) (θ : Torus L χ → ℂ) : Prop :=
  ∀ g, ¬ irreducibleResidue k (matrix F m hm g).val →
    f g = Jordan.green (residueCard F) (θ ∘ w F L χ) (matrix F m hm g)

include hdeg in
theorem field_table (f : GM F m → ℂ) (θ : Torus L χ → ℂ)
    (E : Finset (GM F m)) (S : Finset (Torus L χ))
    (hE : ∀ g, g ∈ E ↔ irreducibleResidue k (matrix F m hm g).val)
    (hS : ∀ t, t ∈ S ↔ nonscalarResidue k l (r L χ hm t))
    (D : RegularTable P₀ f p₀ θ E S) (h : offElliptic F L χ hm f θ) :
    Nonempty (FieldTable k (residueCard F) P₀ f p₀ θ E S) := by
  letI : DecidableEq (Torus L χ) := fun a b => Classical.propDecidable (a = b)
  have hz : ∀ t ∉ S, w F L χ (z F L χ t) = t := by
    intro t ht
    apply w_z F L χ hm
    rwa [hS] at ht
  refine Jordan.fieldTable (matrix F m hm) (z F L χ) _ _ _ _ hE ?_ θ
    (w F L χ) ?_ (z_w F L χ hm) ?_ _ f D ?_
  · intro t ht g hg
    rw [Finset.mem_compl] at ht
    exact (scalar_phase F L χ hm hdeg he π hπ ψ hψ _ g hg).trans (congrArg p₀ (hz t ht))
  · intro a
    rw [Finset.mem_compl,hS,r_w]
    exact fun hn => hn a rfl
  · intro t ht
    rw [Finset.mem_compl] at ht
    exact hz t ht
  · intro g hg
    exact h g (fun h' => hg ((hE g).mpr h'))

end
end GL3LLC.LocalUnram.Residue
