import GL3LLC.LocalSkewReduction
import GL3LLC.LocalUnramExtension
/-!
# The trace complement quotient in Lemma 7.2

Work with integral matrices, then reduce both the lattice and the
determinant. No division by the extension degree is involved.
-/
open LanglandsFirstMainLemma
namespace GL3LLC.LocalUnram.Skew
open DVR
open scoped Matrix Classical
noncomputable section

namespace Frame
variable {A B : Type} [CommRing A] [CommRing B] (D : Frame A B)

def Perp (X : Matrix3 A) := ∀ t, (D.mult t * X).trace = 0

theorem cross_perp (x y : B) : D.Perp (D.cross x y - 1) := by
  intro t
  apply D.inj
  rw [← D.trace,map_mul,map_sub,map_one,D.split_mult,D.split_cross,map_zero]
  rw [mul_sub,mul_one,Matrix.trace_sub]
  simp [Matrix.trace,diag,off,Fin.sum_univ_succ]

theorem zero_diagonal {X : Matrix3 A} (h : D.Perp X) : D.split X 0 0 = 0 := by
  let z : Fin 3 → B := fun j => D.split X j j
  have hrow (i j : Fin 3) := congrArg (fun M => M i j) D.rows
  have hv : z ᵥ* D.V.val = 0 := by
    ext j
    have h1 := hrow 0 j
    have h2 := hrow 1 j
    simp [cycle,Matrix.mul_apply,Fin.sum_univ_succ] at h1 h2
    have hz := congrArg D.i (h (D.V.val 0 j))
    rw [← D.trace,map_zero,map_mul,D.split_mult] at hz
    simpa [z,diag,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,h1,h2,mul_comm] using hz
  have he := congrArg (fun t => (t ᵥ* D.V.inv) 0) hv
  simpa [Matrix.vecMul_vecMul,z] using he

theorem of_perp {X : Matrix3 A} (h : D.Perp X) :
    D.cross (D.split X 0 1) (D.split X 1 0) - 1 = X := by
  apply D.injective
  rw [map_sub,D.split_cross,map_one]
  have h₁ := congrArg (fun M => M 1 0) (D.shape X)
  change D.split X 1 0 = D.σ (D.split X 0 2) at h₁
  rw [h₁]
  refine Eq.trans ?_ (D.shape X).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off,D.zero_diagonal h,D.cube]

theorem cross_eq (x y : B) (h : D.cross x y = 1) : x = 0 ∧ y = 0 := by
  have he := congrArg D.split h
  rw [D.split_cross,map_one] at he
  exact ⟨by simpa [off] using congrArg (fun M => M 0 1) he,
    by simpa [off] using congrArg (fun M => M 1 0) he⟩

theorem cross_zero : D.cross 0 0 = 1 := by
  apply D.injective
  rw [D.split_cross,map_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off]

end Frame

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (g : L ≃ₐ[F] L) (hd : Module.finrank F L = 3) (hf : residueDegree F L = 3)
  (he : ramificationIndex F L = 1) (hg : g ≠ 1)
  (b M : ℕ)

local notation "O" => ringOfIntegers
local notation "D" => integral F L g hd hf hg
local notation "T" => frame F L M g hd hf he hg
attribute [local instance] DVR.fintypeR
local notation "J" => DVR.jet F L M g hf
local notation "B" => Jet.ball J b

/-- Integral trace-orthogonal matrices whose entries vanish modulo p^b. -/
def Layer := {X : Matrix3 (O F) // (D).Perp X ∧ (red F b).mapMatrix X = 0}

local notation "Y" => Layer F L g hd hf hg b

def modLevel (X : Y) := (red F M).mapMatrix X.val

local notation "q" => modLevel F L g hd hf hg b M
abbrev QuotC := Quotient (Setoid.ker q)
local notation "Q" => QuotC F L g hd hf hg b M

theorem reduction_zero_iff (x : O L) : red L b x = 0 ↔ (x:L) ∈ lattice L (b:ℤ) := by
  simpa using red_eq L b x 0

include he in
theorem cross_depth (x y : O L) :
    (red F b).mapMatrix ((D).cross x y - 1) = 0 ↔ red L b x = 0 ∧ red L b y = 0 := by
  rw [map_sub,map_one,sub_eq_zero,← reduce_cross F L b g hd hf he hg]
  exact ⟨Frame.cross_eq _ _ _,by rintro ⟨hx,hy⟩; rw [hx,hy,Frame.cross_zero]⟩

omit [IsGalois F L] in
theorem ball_iff (hb : b ≤ M) (x : O L) :
    red L M x ∈ B ↔ red L b x = 0 := by
  rw [Jet.mem_ball,reduction_zero_iff]
  change b ≤ depth L M (red L M x) ↔ _
  rw [le_depth,and_iff_right hb]

def pair (X : Y) : R L M × R L M :=
  (red L M ((D).split X.val 0 1),red L M ((D).split X.val 1 0))

local notation "P" => pair F L g hd hf hg b M

include he in
theorem matrix_recover (X : Y) : (T).cross (P X).1 (P X).2 - 1 = q X := by
  unfold pair modLevel
  rw [reduce_cross,← map_one (red F M).mapMatrix,← map_sub,Frame.of_perp _ X.property.1]

include he in
theorem pair_mem (hb : b ≤ M) (X : Y) : (P X).1 ∈ B ∧ (P X).2 ∈ B := by
  unfold pair
  rw [ball_iff F L g hf b M hb,ball_iff F L g hf b M hb,← cross_depth F L g hd hf he hg,
    Frame.of_perp _ X.property.1]
  exact X.property.2

include he in
theorem pair_iff (X X' : Y) : P X = P X' ↔ q X = q X' := by
  constructor
  · intro h
    rw [← matrix_recover F L g hd hf he hg b M X, h,matrix_recover F L g hd hf he hg b M X']
  · intro h
    have e := congrArg (T).split h
    unfold modLevel at e
    rw [reduce_split,reduce_split] at e
    exact Prod.ext (congrArg (fun A => A 0 1) e) (congrArg (fun A => A 1 0) e)

variable (hb : b ≤ M)

def coords : Q → (↥B × ↥B) :=
  Quotient.lift (s := Setoid.ker q)
    (fun X => (⟨(P X).1,(pair_mem F L g hd hf he hg b M hb X).1⟩,
               ⟨(P X).2,(pair_mem F L g hd hf he hg b M hb X).2⟩))
    (fun X X' h => by
      have hp := (pair_iff F L g hd hf he hg b M X X').mpr h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp)))

def transverseEquiv : Q ≃ (↥B × ↥B) := by
  apply Equiv.ofBijective (coords F L g hd hf he hg b M hb)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ X =>
    induction y using Quotient.inductionOn with | _ U =>
    intro h
    apply Quotient.sound
    apply (pair_iff F L g hd hf he hg b M X U).mp
    exact Prod.ext (congrArg (fun t => t.1.val) h) (congrArg (fun t => t.2.val) h)
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have hu (z : R L M) (hz : z ∈ B) : red L b (lift L M z) = 0 :=
      (ball_iff F L g hf b M hb _).mp (by rwa [red_lift])
    let X : Y := ⟨(D).cross (lift L M x) (lift L M y) - 1,Frame.cross_perp _ _ _,
      (cross_depth F L g hd hf he hg b _ _).mpr ⟨hu x hx,hu y hy⟩⟩
    refine ⟨Quotient.mk _ X,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (P X).1 = x
      simp [pair,X,Frame.split_cross,off]
    · change (P X).2 = y
      simp [pair,X,Frame.split_cross,off]

theorem det_unit (hp : 1 ≤ b) (X : Y) : IsUnit (1 + X.val).det := by
  have hx : red F b (1 + X.val).det = 1 := by
    rw [RingHom.map_det,map_add,map_one,X.property.2,add_zero,Matrix.det_one]
  have h : (1 + X.val).det - 1 ∈ IsLocalRing.maximalIdeal (O F) := by
    apply Ideal.pow_le_self (n := b) (by omega)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by
      change red F b ((1+X.val).det-1) = 0
      rw [map_sub,hx,map_one,sub_self])
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have e := (IsLocalRing.residue_eq_zero_iff _).mpr h
  rw [map_sub,map_one,sub_eq_zero] at e
  rw [e]
  exact one_ne_zero

def detArg (hp : 1 ≤ b) (X : Y) : unitFiltration F 0 :=
  (unitGroupMulEquivRingOfIntegers F).symm (det_unit F L g hd hf hg b hp X).unit

variable (ν : ContinuousQuasiChar F) (hν : (canonicalLocalQuasiCharData F ν).conductor = M)
  (hp : 1 ≤ b) (η : R L M →* ℂ)
  (hη : ∀ u : unitFiltration F 0, η (unitMap F L M u) = (ν u.val:ℂ)⁻¹)
local notation "arg" => detArg F L g hd hf hg b hp

include he hη in
theorem det_eval (X : Y) :
    (ν (arg X).val:ℂ)⁻¹ = η ((J).off (P X).1 (P X).2).det := by
  rw [← hη,unitMap_apply,detArg,MulEquiv.apply_symm_apply,IsUnit.unit_spec]
  have e : (T).split ((red F M).mapMatrix (1 + X.val)) = (J).off (P X).1 (P X).2 := by
    rw [map_add,map_one,show (red F M).mapMatrix X.val = q X from rfl,
      ← matrix_recover F L g hd hf he hg b M X,add_sub_cancel,Frame.split_cross]
    rfl
  rw [← e,Frame.det,← RingHom.map_det]
  exact congrArg η (base_red F L M he _).symm

include he hν hp hb in
theorem det_congr (X X' : Y) (h : q X = q X') :
    (ν (arg X).val:ℂ)⁻¹ = (ν (arg X').val:ℂ)⁻¹ := by
  obtain ⟨ζ,hζ⟩ := extension F L M he (by omega) ν hν
  rw [det_eval F L g hd hf he hg b M ν hp ζ hζ, (pair_iff F L g hd hf he hg b M _ _).mpr h,
    det_eval F L g hd hf he hg b M ν hp ζ hζ]

def detOnQuot : Q → ℂ :=
  Quotient.lift (s := Setoid.ker q) (fun X => (ν (arg X).val:ℂ)⁻¹)
    (det_congr F L g hd hf he hg b M hb ν hν hp)

set_option maxHeartbeats 760000 in
include he hp hν in
/-- Lemma 7.2 on the quotient of integral trace-orthogonal matrices.
The value uses the actual unit det(1+X) and is independent of the lift. -/
theorem integral_transverse_sum (hm : 2*b ≤ M) :
    letI := Fintype.ofEquiv _ (transverseEquiv F L g hd hf he hg b M (by omega)).symm
    ∑ z : Q, detOnQuot F L g hd hf he hg b M (by omega) ν hν hp z =
      (residueCard F:ℂ)^(3*M) := by
  let e := transverseEquiv F L g hd hf he hg b M (by omega)
  letI := Fintype.ofEquiv _ e.symm
  obtain ⟨ζ,hζ⟩ := extension F L M he (by omega) ν hν
  let f : (↥B × ↥B) → ℂ := fun z => ζ ((J).off z.1.val z.2.val).det
  calc
    _ = ∑ z : Q, f (e z) := by
      apply Finset.sum_congr rfl
      intro z _
      induction z using Quotient.inductionOn with | _ X =>
      exact det_eval F L g hd hf he hg b M ν hp ζ hζ X
    _ = ∑ z, f z := e.sum_comp f
    _ = _ := by
      rw [Fintype.sum_prod_type]
      dsimp only [f]
      rw [Finset.sum_coe_sort B (fun x => ∑ y : ↥B, ζ ((J).off x y.val).det)]
      have e' (x : R L M) := Finset.sum_coe_sort B (fun y => ζ ((J).off x y).det)
      simp_rw [e']
      exact DVR.transverse_sum F L M hd hf he g hg ν hν ζ hζ b hp hm

end
end GL3LLC.LocalUnram.Skew
