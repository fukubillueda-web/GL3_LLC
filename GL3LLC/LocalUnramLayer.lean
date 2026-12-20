import GL3LLC.LocalUnramLast

/-!
# Nondegenerate last-layer pairings and matrix translation

We construct the translation data independently of the representation.
Only the restriction of its character remains as input.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram

noncomputable section

variable {V : Type} [AddCommGroup V] {G : Type} [Group G] {P : G → ℂ}

/-- A fixed choice of last-layer translations, with the character
and the reduction map computed independently of the type. -/
structure Layer (V : Type) [AddCommGroup V] (G : Type) [Group G] (P : G → ℂ) where
  finite : Fintype V
  shift : V → G
  res : G → V
  stable : ∀ g u, res (g * shift u) = res g
  pair : V → Multiplicative V →* ℂˣ
  additive : ∀ a b, pair (a+b) = pair a * pair b
  perfect : Function.Injective pair
  phase : ∀ g u, P (g * shift u) = P g * (pair (res g) (Multiplicative.ofAdd u):ℂ)

/-- The character restriction in the specified coordinates. -/
structure Restriction (A : Layer V G P) (χ : G → ℂ) (d : V) where
  I : Type
  [finiteI : Fintype I]
  b : I → V
  coeff : G → I → ℂ
  expand : ∀ g u, χ (g * A.shift u) =
    (A.pair d (Multiplicative.ofAdd u):ℂ)⁻¹ *
      ∑ i, coeff g i * (A.pair (b i) (Multiplicative.ofAdd u):ℂ)⁻¹

attribute [instance] Restriction.finiteI

def Restriction.last {A : Layer V G P} {χ : G → ℂ} {d : V}
    (B : Restriction A χ d) : Last V G P χ d where
  A := Multiplicative V
  finiteA := by letI := A.finite; infer_instance
  shift := fun u => A.shift u.toAdd
  res := A.res
  stable := fun g u => A.stable g u.toAdd
  pair := A.pair
  additive := A.additive
  perfect := A.perfect
  trivial := by
    have h := A.additive 0 0
    rw [zero_add] at h
    exact mul_left_cancel (h.symm.trans (mul_one (A.pair 0)).symm)
  phase := fun g u => A.phase g u.toAdd
  I := B.I
  b := B.b
  coeff := B.coeff
  expand := fun g u => B.expand g u.toAdd

namespace Top

open DVR

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : ℕ) (hm : 1 < M)
  (π : Fˣ) (hπ : ord F (π:F) = 1)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)

local notation "k" => ResidueField F
local notation "e" => character F M hm π hπ ψ

section Pair

def pair (hψ : ψ.conductor = 0) (B : V → V → k)
    (hb : ∀ a x y, B a (x+y) = B a x + B a y) (a : V) : Multiplicative V →* ℂˣ where
  toFun u := e (B a u.toAdd)
  map_one' := by
    have h := hb a 0 0
    rw [zero_add] at h
    have h' := character_add F M hm π hπ ψ hψ (B a 0) (B a 0)
    rw [← h] at h'
    exact mul_left_cancel (h'.symm.trans (mul_one (e (B a 0))).symm)
  map_mul' x y := by
    change e (B a (x.toAdd+y.toAdd)) = _
    rw [hb, character_add F M hm π hπ ψ hψ]

theorem pair_add (B : V → V → ResidueField F)
    (hb : ∀ a x y, B a (x+y) = B a x + B a y)
    (ha : ∀ a b x, B (a+b) x = B a x + B b x)
    (a b : V) :
    pair F M hm π hπ ψ hψ B hb (a+b) =
      pair F M hm π hπ ψ hψ B hb a * pair F M hm π hπ ψ hψ B hb b := by
  apply MonoidHom.ext
  intro u
  apply Units.ext
  change (e (B (a+b) u.toAdd):ℂ) = (e (B a u.toAdd):ℂ) * (e (B b u.toAdd):ℂ)
  rw [ha,character_add F M hm π hπ ψ hψ,Units.val_mul]

theorem perfect (B : V → V → ResidueField F)
    (hb : ∀ a x y, B a (x+y) = B a x + B a y)
    (ha : ∀ a b x, B (a+b) x = B a x + B b x)
    (h : ∀ a : V, a ≠ 0 → Function.Surjective (B a)) :
    Function.Injective (pair F M hm π hπ ψ hψ B hb) := by
  intro a b he
  by_contra hn
  obtain ⟨y,hy⟩ := nontrivial F M hm π hπ ψ hψ
  obtain ⟨x,hx⟩ := h (a-b) (sub_ne_zero.mpr hn) y
  have hb' := DFunLike.congr_fun he (Multiplicative.ofAdd x)
  change e (B a x) = e (B b x) at hb'
  have ht := ha (a-b) b x
  rw [sub_add_cancel,hx] at ht
  rw [ht,character_add F M hm π hπ ψ hψ] at hb'
  exact hy (mul_right_cancel (hb'.trans (one_mul _).symm))

end Pair

def matrixRes (g : GM F M) : Matrix3 k := (residue F M hm).mapMatrix g.val

local notation "δ" => Top.insert F M hm π hπ
local notation "ρ" => residue F M hm

theorem matrix_mul_insert (g : Matrix3 (R F M)) (u : Matrix3 k) :
    g * u.map δ = (((ρ).mapMatrix g) * u).map δ := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,RingHom.mapMatrix_apply]
  exact Finset.sum_congr rfl fun l _ => mul_insert F M hm π hπ (g i l) (u l j)

theorem matrix_residue_insert (u : Matrix3 k) : (ρ).mapMatrix (u.map δ) = 0 := by
  ext i j
  exact residue_insert F M hm π hπ _

theorem square_zero (u : Matrix3 k) : u.map δ * u.map δ = 0 := by
  rw [matrix_mul_insert F M hm π hπ,matrix_residue_insert F M hm π hπ,zero_mul]
  ext i j
  exact map_zero δ

def matrixShift (u : Matrix3 k) : GM F M where
  val := 1 + u.map δ
  inv := 1 - u.map δ
  val_inv := by rw [mul_sub, mul_one, add_mul,one_mul,square_zero F M hm π hπ]; abel
  inv_val := by rw [mul_add, mul_one, sub_mul,one_mul,square_zero F M hm π hπ]; abel

theorem matrix_stable (g : GM F M) (u : Matrix3 k) :
    matrixRes F M hm (g * matrixShift F M hm π hπ u) = matrixRes F M hm g := by
  change (ρ).mapMatrix (g.val * (1 + u.map δ)) = (ρ).mapMatrix g.val
  rw [map_mul,map_add,map_one,matrix_residue_insert F M hm π hπ,add_zero,mul_one]

theorem trace_translate (g : GM F M) (u : Matrix3 k) :
    (g * matrixShift F M hm π hπ u).val.trace =
      g.val.trace + δ (matrixRes F M hm g * u).trace := by
  change (g.val * (1 + u.map δ)).trace = _
  rw [mul_add,mul_one,matrix_mul_insert F M hm π hπ,Matrix.trace_add,
    AddMonoidHom.map_trace]
  rfl

theorem close (g : GM F M) (u : Matrix3 k) :
    closeTrace F g (g * matrixShift F M hm π hπ u) := by
  let y := g * matrixShift F M hm π hπ u
  let x := teichmuller F (matrixRes F M hm g * u).trace
  have h : red F M (liftTrace F y - liftTrace F g) = red F M (scale F M π hπ * x) := by
    rw [map_sub]
    change red F M (lift F M y.val.trace) - red F M (lift F M g.val.trace) = _
    rw [red_lift,red_lift, show y = g * matrixShift F M hm π hπ u from rfl,trace_translate F M hm π hπ,add_sub_cancel_left]
    rfl
  have hv := (red_eq F M _ _).mp h
  have hx : (x:F) ∈ lattice F 0 := (mem_lattice_zero_iff F).mpr x.property
  have hy := mul_mem_lattice F (scale_mem F M hm π hπ) hx
  rw [add_zero] at hy
  have hz := add_mem_lattice F (lattice_antitone F (show (M:ℤ)-1 ≤ M by omega) hv) hy
  change _ - ((scale F M π hπ:F) * x) + ((scale F M π hπ:F) * x) ∈ _ at hz
  rw [sub_add_cancel] at hz
  exact hz

theorem matrix_surjective (a : Matrix3 k) (ha : a ≠ 0) :
    Function.Surjective (fun x => (a*x).trace) := by
  obtain ⟨i,j,hij⟩ : ∃ i j, a i j ≠ 0 := by
    by_contra! h
    exact ha (Matrix.ext fun i j => h i j)
  intro y
  refine ⟨Matrix.single j i (y / a i j), ?_⟩
  dsimp only
  rw [Matrix.trace_mul_comm,Matrix.trace_single_mul,smul_eq_mul,div_mul_cancel₀ _ hij]

def matrixLayer : Layer (Matrix3 k) (GM F M) (matrixPhase F M π ψ 0) where
  finite := by letI := residueFieldFintype F; infer_instance
  shift := matrixShift F M hm π hπ
  res := matrixRes F M hm
  stable := matrix_stable F M hm π hπ
  pair := pair F M hm π hπ ψ hψ (fun a x : Matrix3 k => (a*x).trace)
    (fun a x y => by rw [mul_add,Matrix.trace_add])
  additive := pair_add F M hm π hπ ψ hψ (fun a x : Matrix3 k => (a*x).trace)
    (fun a x y => by rw [mul_add,Matrix.trace_add]) (fun a b x => by rw [add_mul,Matrix.trace_add])
  perfect := perfect F M hm π hπ ψ hψ (fun a x : Matrix3 k => (a*x).trace)
    (fun a x y => by rw [mul_add,Matrix.trace_add]) (fun a b x => by rw [add_mul,Matrix.trace_add]) (matrix_surjective F)
  phase := by
    intro g u
    have h (x : GM F M) : matrixPhase F M π ψ 0 x = (additive F M π ψ x.val.trace:ℂ) := by
      rw [matrixPhase,pow_zero,one_mul]
      rfl
    rw [h,h,trace_translate F M hm π hπ, additive_add F M π hπ ψ hψ,Units.val_mul]
    rfl

end Top
end
end GL3LLC.LocalUnram

