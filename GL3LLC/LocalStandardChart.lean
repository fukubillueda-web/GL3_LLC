import GL3LLC.LocalStandardBlocks
import GL3LLC.LanglandsQuotients

/-!
# A compact-open test around a matrix of rank two

Use the eight entries other than the bottom right as free coordinates.
For fixed values of these entries, the change of central coordinate
is just a translation, so no matrix Jacobian is needed.
-/

open LanglandsFirstMainLemma Filter Topology

namespace GL3LLC.Full.LocalStandard

open GodementJacquet Section17DeterminantDepth Section17IwahoriFixedVector

noncomputable section

variable {F : Type} [Field F]

abbrev Base (F : Type) := Fin 8 → F

def block (p : Base F) (z : F) : Mat F :=
  !![1+p 0,p 1,p 4; p 2,1+p 3,p 5; p 6,p 7,z]

def minor (p : Base F) : F := (1+p 0)*(1+p 3) - p 1*p 2

def x₀ (p : Base F) : F := ((1+p 3)*p 4 - p 1*p 5) / minor p

def x₁ (p : Base F) : F := ((1+p 0)*p 5 - p 2*p 4) / minor p

def shift (p : Base F) : F := p 6 * x₀ p + p 7 * x₁ p

def left (p : Base F) : Mat F :=
  !![1+p 0,p 1,0; p 2,1+p 3,0; p 6,p 7,1]

def right (p : Base F) : Mat F :=
  !![1,0,x₀ p; 0,1,x₁ p; 0,0,1]

def diag (t : F) : Mat F := !![1,0,0;0,1,0;0,0,t]

theorem diag_det (t : F) : (diag t).det = t := by simp [diag,Matrix.det_fin_three]

def diagUnit (t : Fˣ) : Group3 F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (diag (t:F)) (by rw [diag_det]; exact t.ne_zero)

theorem block_factor (p : Base F) (h : minor p ≠ 0) (t : F) :
    block p (t + shift p) = left p * diag t * right p := by
  have h₀ : (1+p 0) * x₀ p + p 1 * x₁ p = p 4 := by
    unfold x₀ x₁
    field_simp
    unfold minor
    ring
  have h₁ : p 2 * x₀ p + (1+p 3) * x₁ p = p 5 := by
    unfold x₀ x₁
    field_simp
    unfold minor
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block,left,right,diag,shift,Matrix.mul_apply,Fin.sum_univ_succ,h₀,h₁]
  ring

theorem block_det (p : Base F) (h : minor p ≠ 0) (t : F) :
    (block p (t + shift p)).det = minor p * t := by
  rw [block_factor p h, Matrix.det_mul, Matrix.det_mul, diag_det]
  simp [left,right,Matrix.det_fin_three,minor]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem minor_cts : ContinuousAt (minor (F := F)) 0 := by
  unfold minor
  fun_prop

private theorem x₀_cts : ContinuousAt (x₀ (F := F)) 0 := by
  exact ContinuousAt.div (by fun_prop) minor_cts (by simp [minor])

private theorem x₁_cts : ContinuousAt (x₁ (F := F)) 0 := by
  exact ContinuousAt.div (by fun_prop) minor_cts (by simp [minor])

private theorem near_minor :
    ∀ᶠ p : Base F in 𝓝 0, ord F (minor p) = 0 := by
  have ht : ContinuousAt (fun p : Base F => minor p - 1) 0 := minor_cts.sub continuousAt_const
  filter_upwards [ht.preimage_mem_nhds ((lattice_isOpen F 1).mem_nhds
    (by simp [minor]))] with p hp
  have hh := (mem_lattice F).mp (show minor p - 1 ∈ lattice F 1 from hp)
  have h : ord F 1 < ord F (minor p - 1) := by
    rw [ord_one]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (show (0:ℤ) < 1 by decide)) hh
  have he := ord_add_eq_min F h.ne
  rwa [add_sub_cancel, min_eq_left h.le,ord_one] at he

private theorem near_shift :
    ∀ᶠ p : Base F in 𝓝 0, shift p ∈ lattice F 0 := by
  have ht : ContinuousAt (shift (F := F)) 0 :=
    (ContinuousAt.mul (continuous_apply (6 : Fin 8)).continuousAt x₀_cts).add (ContinuousAt.mul (continuous_apply (7 : Fin 8)).continuousAt x₁_cts)
  exact ht.preimage_mem_nhds ((lattice_isOpen F 0).mem_nhds (by simp [shift]))

private theorem near_left (d : ℕ) :
    ∀ᶠ p : Base F in 𝓝 0, HasEntryDepth F d (left p - 1) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have ht : ContinuousAt (fun p : Base F => (left p - 1) i j) 0 := by
    fin_cases i <;> fin_cases j <;> simp [left] <;>
      first | exact (continuous_apply _).continuousAt | fun_prop
  exact ht.preimage_mem_nhds ((lattice_isOpen F _).mem_nhds (by
    fin_cases i <;> fin_cases j <;> simp [left]))

private theorem near_right (d : ℕ) :
    ∀ᶠ p : Base F in 𝓝 0, HasEntryDepth F d (right p - 1) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have ht : ContinuousAt (fun p : Base F => (right p - 1) i j) 0 := by
    fin_cases i <;> fin_cases j <;> simp [right] <;>
      first | exact x₀_cts | exact x₁_cts | fun_prop
  exact ht.preimage_mem_nhds ((lattice_isOpen F _).mem_nhds (by
    fin_cases i <;> fin_cases j <;> simp [right,x₀,x₁]))

def box (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : Fin 8 → ℤ) : Set (Base F) :=
  {p | ∀ i, p i ∈ lattice F (d i)}

theorem shrink {P : Base F → Prop} (h : ∀ᶠ p : Base F in 𝓝 0, P p) :
    ∃ d, ∀ p ∈ box F d, P p := by
  rw [Filter.Eventually,nhds_pi] at h
  obtain ⟨⟨_,d⟩,_,hd⟩ := (Filter.hasBasis_pi
    (fun _ : Fin 8 => lattice_nhds_zero_hasBasis F)).mem_iff.mp h
  exact ⟨d, fun p hp => hd (fun i _ => hp i)⟩

open scoped Classical in
def evalMat (f : Group3 F → ℂ) (X : Mat F) : ℂ :=
  if h : X.det ≠ 0 then f (Matrix.GeneralLinearGroup.mkOfDetNeZero X h) else 0

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem evalMat_unit (f : Group3 F → ℂ) (g : Group3 F) : evalMat f g.val = f g := by
  rw [evalMat,dif_pos (show g.val.det ≠ 0 from (Matrix.GeneralLinearGroup.det g).ne_zero)]
  exact congrArg f (Units.ext rfl)

/-- A whole compact-open box works simultaneously for all nonzero `t`. -/
theorem box_invariance (A : Irr F) {f : Group3 F → ℂ} (hf : IsCoefficient F A.rep f) :
    ∃ d, ∀ p ∈ box F d, ord F (minor p) = 0 ∧ shift p ∈ lattice F 0 ∧
      ∀ t : Fˣ, evalMat f (block p ((t:F) + shift p)) = f (diagUnit t) := by
  obtain ⟨v,l,hf,K,ho,hK⟩ := hf
  obtain ⟨a,ha,hs⟩ := A.smooth v
  obtain ⟨b,hb,hb'⟩ := Steinberg.exists_entry_depth F (K : Set (Group3 F))
    (ho.mem_nhds (one_mem K))
  apply shrink
  filter_upwards [near_minor,near_shift,near_left b,near_right a] with p hm hz hL hR
  refine ⟨hm,hz,fun t => ?_⟩
  let L := oneAddGL F hb _ hL
  let R := oneAddGL F ha _ hR
  have he : block p ((t:F) + shift p) = (L * diagUnit t * R).val := by
    rw [block_factor _ ((ord_ne_top_iff F).mp (by rw [hm]; simp)),Units.val_mul,Units.val_mul]
    simp [L,R,diagUnit]
  rw [he,evalMat_unit,hf,hf,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
    hs _ hR,hK L (hb' _ hL)]

end
end GL3LLC.Full.LocalStandard

