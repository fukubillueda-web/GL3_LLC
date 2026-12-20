import GL3LLC.LocalUnramLayer

/-!
# The top layer of the unramified torus

The phase uses the given additive character over the cubic field,
which will be the pullback along the field trace. Its conductor is
the base conductor by unramifiedness.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram
noncomputable section

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

abbrev Torus (χ : LocalQuasiCharData L) :=
  UnitFiltrationQuotient L 0 χ.conductor (Nat.zero_le _)

scoped instance torusFinite (χ : LocalQuasiCharData L) : Fintype (Torus L χ) :=
  unitFiltrationQuotientFintype L (Nat.zero_le χ.conductor)

def torusPhase (χ : LocalQuasiCharData L) (φ : LocalAddCharData L)
    (Γ : AdmissibleGamma L χ φ) (t : Torus L χ) : ℂ :=
  let u := (unitFiltrationQuotientMk_surjective L (Nat.zero_le χ.conductor) t).choose
  φ.character (((u : Lˣ):L) / (Γ.val : L))

namespace Top

open DVR

variable (χ : LocalQuasiCharData L) (hm : 1 < χ.conductor)
  (π : Lˣ) (hπ : ord L (π:L) = 1)


local notation "M₀" => LocalQuasiCharData.conductor χ
local notation "k" => ResidueField L
local notation "δ" => Top.insert L M₀ hm π hπ
local notation "ρ" => residue L M₀ hm

def representative (t : Torus L χ) : unitFiltration L 0 :=
  (unitFiltrationQuotientMk_surjective L (Nat.zero_le M₀) t).choose

def coordinate (t : Torus L χ) : R L M₀ :=
  red L M₀ (unitGroupMulEquivRingOfIntegers L (representative L χ t))

theorem coordinate_mk (u : unitFiltration L 0) :
    coordinate L χ (unitFiltrationQuotientMk L (Nat.zero_le M₀) u) =
      red L M₀ (unitGroupMulEquivRingOfIntegers L u) := by
  let t := unitFiltrationQuotientMk L (Nat.zero_le M₀) u
  have ht : unitFiltrationQuotientMk L (Nat.zero_le M₀) (representative L χ t) =
      unitFiltrationQuotientMk L (Nat.zero_le M₀) u :=
    (unitFiltrationQuotientMk_surjective L (Nat.zero_le M₀) t).choose_spec
  rw [unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth] at ht
  exact (red_eq L M₀ _ _).mpr ht

theorem coordinate_mul (t u : Torus L χ) :
    coordinate L χ (t*u) = coordinate L χ t * coordinate L χ u := by
  obtain ⟨a,rfl⟩ := unitFiltrationQuotientMk_surjective L (Nat.zero_le M₀) t
  obtain ⟨b,rfl⟩ := unitFiltrationQuotientMk_surjective L (Nat.zero_le M₀) u
  rw [← map_mul,coordinate_mk,coordinate_mk,coordinate_mk]
  exact map_mul (red L M₀) (unitGroupMulEquivRingOfIntegers L a : ringOfIntegers L)
    (unitGroupMulEquivRingOfIntegers L b : ringOfIntegers L)

def torusShift (u : k) : Torus L χ :=
  let z : ringOfIntegers L := 1 + scale L M₀ π hπ * teichmuller L u
  let h : IsUnit z := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change residueMap L z ≠ 0
    have hs : residueMap L (scale L M₀ π hπ) = 0 :=
      (residueMap_eq_zero_iff L _).mpr
        (lattice_antitone L (by omega) (scale_mem L M₀ hm π hπ))
    dsimp only [z]
    rw [map_add,map_one,map_mul,hs,zero_mul,add_zero]
    exact one_ne_zero
  unitFiltrationQuotientMk L (Nat.zero_le M₀) ((unitGroupMulEquivRingOfIntegers L).symm h.unit)

theorem coordinate_shift (u : k) :
    coordinate L χ (torusShift L χ hm π hπ u) = 1 + δ u := by
  rw [torusShift, coordinate_mk]
  simp only [MulEquiv.apply_symm_apply,IsUnit.unit_spec,map_add,map_one]
  rfl

theorem torus_stable (t : Torus L χ) (u : k) :
    ρ (coordinate L χ (t * torusShift L χ hm π hπ u)) = ρ (coordinate L χ t) := by
  rw [coordinate_mul,coordinate_shift,map_mul,map_add,map_one,
    residue_insert L M₀ hm π hπ,add_zero,mul_one]

variable (ψ : LocalAddCharData L) (hψ : ψ.conductor = 0)

include hπ hψ in
theorem torus_coordinate (Γ : AdmissibleGamma L χ ψ) (hd : Γ.val = π^M₀)
    (t : Torus L χ) :
    torusPhase L χ ψ Γ t = (additive L M₀ π ψ (coordinate L χ t):ℂ) := by
  rw [coordinate,additive_red L M₀ π hπ ψ hψ]
  change (ψ.character (((representative L χ t:Lˣ):L) / (Γ.val : L)):ℂ) = _
  rw [hd,Units.val_pow_eq_pow_val]
  rfl

def torusLayer (hm : 1 < M₀) (π : Lˣ) (hπ : ord L (π:L) = 1)
    (ψ : LocalAddCharData L) (hψ : ψ.conductor = 0)
    (Γ : AdmissibleGamma L χ ψ) (hd : Γ.val = π^M₀) :
    Layer k (Torus L χ) (torusPhase L χ ψ Γ) where
  finite := residueFieldFintype L
  shift := torusShift L χ hm π hπ
  res := fun t => residue L M₀ hm (coordinate L χ t)
  stable := torus_stable L χ hm π hπ
  pair := pair L M₀ hm π hπ ψ hψ (fun a x : k => a*x) mul_add
  additive := pair_add L M₀ hm π hπ ψ hψ (fun a x : k => a*x) mul_add add_mul
  perfect := perfect L M₀ hm π hπ ψ hψ (fun a x : k => a*x) mul_add add_mul
    (fun a ha y => ⟨y/a, mul_div_cancel₀ y ha⟩)
  phase := by
    intro t u
    rw [torus_coordinate L χ π hπ ψ hψ Γ hd,torus_coordinate L χ π hπ ψ hψ Γ hd,
      coordinate_mul,coordinate_shift,mul_add,mul_one,mul_insert L M₀ hm π hπ,
      additive_add L M₀ π hπ ψ hψ,Units.val_mul]
    rfl

end Top

section Orbit
open scoped Classical

variable {G T : Type} [Group G] [Group T] [Fintype G] [Fintype T]
  {P : G → ℂ} {p : T → ℂ}
  (k l : Type) [Field k] [Field l] [Algebra k l]

/-- The restriction of the local type to the specified last subgroups
and the regular character table. No Fourier phase data occurs here. -/
structure RegularRestriction (A : Layer (Matrix3 k) G P) (B : Layer l T p)
    (χ : G → ℂ) (θ : T → ℂ) where
  c : k
  g : Restriction A χ (c • (1 : Matrix3 k))
  t : Restriction B θ (algebraMap k l c)
  matrix : ∀ i, irreducibleResidue k (g.b i)
  torus : ∀ i, nonscalarResidue k l (t.b i)
  table : RegularTable P χ p θ
    (g.last.selected (irreducibleResidue k)) (t.last.selected (nonscalarResidue k l))

/-- On inflation only the twist acts on the last subgroups. -/
structure InflatedRestriction (A : Layer (Matrix3 k) G P) (B : Layer l T p)
    (χ : G → ℂ) (θ : T → ℂ) {U : Type} {q M : ℕ} (r : ℕ) (W : Window q M U) where
  c : kˣ
  matrix : ∀ g u, χ (g * A.shift u) =
    (A.pair ((c:k) • (1 : Matrix3 k)) (Multiplicative.ofAdd u):ℂ)⁻¹ * χ g
  torus : ∀ t u, θ (t * B.shift u) =
    (B.pair (algebraMap k l (c:k)) (Multiplicative.ofAdd u):ℂ)⁻¹ * θ t
  table : InducingTable q r M P χ p θ
    (Finset.univ.filter fun g => A.res g = (c:k) • (1 : Matrix3 k))
    (Finset.univ.filter fun t => B.res t = algebraMap k l (c:k)) W

def Restriction.inflated {V : Type} [AddCommGroup V] (A : Layer V G P)
    (χ : G → ℂ) (d : V)
    (h : ∀ g u, χ (g * A.shift u) =
      (A.pair d (Multiplicative.ofAdd u):ℂ)⁻¹ * χ g) :
    Restriction A χ d where
  I := Unit
  b := fun _ => 0
  coeff := fun g _ => χ g
  expand := by
    intro g u
    have h0 : A.pair 0 = 1 := by
      have he := A.additive 0 0
      rw [zero_add] at he
      exact mul_left_cancel (he.symm.trans (mul_one (A.pair 0)).symm)
    simp [h,h0]

variable {A : Layer (Matrix3 k) G P} {B : Layer l T p} {χ : G → ℂ} {θ : T → ℂ}

def RegularRestriction.orbit (D : RegularRestriction k l A B χ θ) (S : G → G → Prop)
    (hc : ∀ x u, S x (x * A.shift u)) : RegularOrbit k l P χ p θ S where
  c := D.c
  g := D.g.last
  t := D.t.last
  matrix := D.matrix
  torus := D.torus
  congruent := fun x u => hc x u.toAdd
  table := D.table

def InflatedRestriction.orbit {q r M : ℕ} {U : Type} {W : Window q M U}
    (D : InflatedRestriction k l A B χ θ r W) (S : G → G → Prop)
    (hc : ∀ x u, S x (x * A.shift u)) : InflatedOrbit k l q r M P χ p θ S W where
  c := D.c
  g := (Restriction.inflated A χ _ D.matrix).last
  t := (Restriction.inflated B θ _ D.torus).last
  matrix := fun _ => rfl
  torus := fun _ => rfl
  congruent := fun x u => hc x u.toAdd
  table := by
    convert D.table using 1 <;> ext <;> simp [Last.selected,Restriction.last]

end Orbit

end
end GL3LLC.LocalUnram

