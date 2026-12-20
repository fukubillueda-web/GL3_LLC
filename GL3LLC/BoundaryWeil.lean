import GL3LLC.LocalWeilWild
import GL3LLC.StrictBetaNormalization

/-!
# The initial boundary character on the Weil side

At depth `j = max (2*h) (3*d) - h` the cubic norm agrees with the
linear trace modulo the base layer `d+1`. For a small twist the whole
norm lies in that layer. For a large twist the trace covers the preceding
layer, where the base character is nontrivial. These alternatives determine
all twist conductors, including that of the discriminant-corrected line.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicWeil

open LocalWeil CubicInductionConstant CubicNoNormPullback CubicResidueData
open CubicStationaryArithmetic ArtinTraceCharacter StationaryQuadraticConductor
open MonomialInduction

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (hchar : residueCharacteristic F = 3) (h : ℕ) (hh : 0 < h) (hp : ¬ 3 ∣ 2*h)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (hderiv : ord E (Polynomial.aeval (pi : E)
    (Polynomial.derivative (minpoly F (pi : E)))) = (((h : ℤ) + 2) : WithTop ℤ))
  (χ : ContinuousQuasiChar E) (hχ : IsMultiplicativeConductor E χ (h+1))

include hdeg hres hpi hh hderiv in
/-- The linear trace formula on the half-depth layer forces the exact
boundary conductor. -/
theorem boundary_conductor (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (β : E) (hβ : ord E β = ((-((2*h : ℕ) : ℤ) : ℤ) : WithTop ℤ))
    (hlin : ∀ u : Eˣ, u ∈ unitFiltration E h →
      χ u = ψ.character (Algebra.trace F E (β * ((u : E) - 1)))) :
    IsMultiplicativeConductor E χ (h+1) := by
  let ψE := traceAddCharData F E ψ
  have hc : ψE.conductor = (h : ℤ) - 1 := CubicTraceImage.traceAddCharData_conductor
    F E hdeg hres h pi hpi hderiv ψ hψ
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro u hu
    rw [hlin u (unitFiltration_antitone E (by omega) hu)]
    have hx := unit_displacement_mem E (by omega : 0 < h+1) hu
    have hb : β ∈ lattice E (-((2*h : ℕ) : ℤ)) := (mem_lattice E).mpr hβ.ge
    exact (ψE.trivialOnLattice_iff _).mpr (by omega) _ (mul_mem_lattice E hb hx)
  intro hvan
  obtain ⟨y, hy, hy'⟩ := ψE.isConductor.exists_ne_one_of_lt (r := -(h : ℤ)) (by omega)
  have hx : y / β ∈ lattice E (h : ℤ) := by
    rw [div_mem_lattice_iff E _ _ _ _ hβ, show -((2*h : ℕ) : ℤ) + h = -(h : ℤ) by omega]
    exact hy
  let u := positiveUnitOfLattice E hh ⟨_, hx⟩
  have hb : β ≠ 0 := (ord_ne_top_iff E).mp (by rw [hβ]; exact WithTop.coe_ne_top)
  have hv := hvan u.val u.property
  rw [hlin u.val u.property, show (u.val : E) = 1 + y / β from coe_positiveUnitOfLattice E _ _,
    add_sub_cancel_left, mul_div_cancel₀ _ hb] at hv
  exact hy' hv

include hdeg hres hpi hderiv in
private theorem boundary_trace_mem {j : ℤ} {x : E} (hx : x ∈ lattice E j) :
    Algebra.trace F E x ∈ lattice F ((j + ((h : ℤ) + 2)) / 3) := by
  change Algebra.trace F E x ∈ (lattice F _ : Set F)
  rw [← CubicTraceImage.trace_lattice_eq F E hdeg hres pi hpi ((h : ℤ)+2) hderiv]
  exact ⟨x, hx, rfl⟩

include hdeg hres hpi hchar hderiv

/-- The terms of degree two and three in the norm vanish one layer
beyond the base character's Swan depth. -/
private theorem boundary_norm_error (j d : ℕ) (hd : d < j) (ht : 3*d ≤ j+h)
    (u : Eˣ) (hu : u ∈ unitFiltration E j) :
    (normUnits F E u : F) - (1 + Algebra.trace F E ((u : E) - 1)) ∈
      lattice F ((d+1 : ℕ) : ℤ) := by
  let x := (u : E) - 1
  have hx : x ∈ lattice E (j : ℤ) := unit_displacement_mem E (by omega) hu
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h2])
  have hA := boundary_trace_mem F E hdeg hres h pi hpi hderiv hx
  have hT := boundary_trace_mem F E hdeg hres h pi hpi hderiv (mul_mem_lattice E hx hx)
  have hnorm : (normUnits F E u : F) = Algebra.norm F (1 + x) := by
    rw [coe_normUnits, norm_apply, show 1 + x = (u : E) by dsimp [x]; ring]
  change (normUnits F E u : F) - (1 + Algebra.trace F E x) ∈ _
  rw [hnorm, StationaryCubicNormExpansion.norm_one_add_cubic F E hdeg h2ne,
    add_assoc (1 + _), add_sub_cancel_left]
  apply add_mem_lattice F
  · rw [div_mem_lattice_iff F 2 _ 0 _ h2, pow_two, pow_two]
    exact sub_mem_lattice F (lattice_antitone F (by omega) (mul_mem_lattice F hA hA))
      (lattice_antitone F (by omega) hT)
  · rw [mem_lattice, ord_norm, hres, one_nsmul]
    exact (WithTop.coe_le_coe.mpr (by omega)).trans hx

private theorem boundary_norm_mem (j d : ℕ) (hd : d < j) (ht : 3*d < j+h)
    (u : Eˣ) (hu : u ∈ unitFiltration E j) :
    normUnits F E u ∈ unitFiltration F (d+1) := by
  have herr := boundary_norm_error F E hdeg hres hchar h pi hpi hderiv j d hd ht.le u hu
  have htrace := boundary_trace_mem F E hdeg hres h pi hpi hderiv
    (unit_displacement_mem E (by omega : 0 < j) hu)
  have ht' := lattice_antitone F (show ((d+1 : ℕ) : ℤ) ≤ _ by omega) htrace
  apply (mem_unitFiltration_succ_iff_sub_mem_lattice F d _).mpr
  convert add_mem_lattice F herr ht' using 1
  ring

open FiniteGaloisRepresentations CubicNormalOverfield
open scoped Classical CubicNormalOverfield

omit hdeg hres hpi hderiv [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [ValuativeExtension F E] in
private theorem boundary_discriminant (u : Fˣ) (hu : u ∈ unitFiltration F 1) :
    discriminantDet F E u = 1 := by
  have hx := unit_displacement_mem F (by decide : 0 < 1) hu
  have hu0 : (u : F) ∈ lattice F 0 := (mem_lattice F).mpr
    (mem_unitGroup_iff_ord_eq_zero F u |>.mp (unitFiltration_le_unitGroup F _ hu)).ge
  let t : ringOfIntegers F := ⟨_, (mem_lattice_zero_iff F).mp hu0⟩
  obtain ⟨r, hr, _, hr0⟩ := StrictBetaNormalization.principal_root F hchar 2 (by decide)
    t 1 le_rfl hx
  let v := Units.mk0 (r : F) ((ord_ne_top_iff F).mp (by simp [hr0]))
  have huv : u = v ^ 2 := Units.ext hr.symm
  -- The determinant of induction of one is the sign on the embeddings.
  have hsq : discriminantDet F E ^ 2 = 1 := by
    unfold discriminantDet
    rw [determinantCharacter_ind_one F E (overfield F E), ← map_pow]
    have hs : permutationSign (overfield F E ≃ₐ[F] overfield F E)
        (E →ₐ[F] overfield F E) ^ 2 = 1 := by
      exact MonoidHom.ext fun g => permutationSign_sq _ _ g
    rw [hs, map_one]
  rw [sq] at hsq
  rw [huv, map_pow, sq]
  exact DFunLike.congr_fun hsq v

variable [IsTopologicalRing F] [IsModuleTopology F E]
include hh hp hχ

/-- The exact conductor of every base twist of the corrected inducing line. -/
theorem boundary_twistConductors :
    TwistConductors F E (2*h) h (χ * (discriminantDet F E).compNorm) := by
  intro ν
  let d := ν.conductor - 1
  let j := S (2*h) d - h
  have hj : h ≤ j := by unfold j S; omega
  have hd : d < j := by unfold j S; omega
  have ht : 3*d ≤ j+h := by unfold j S; omega
  let θ : ContinuousQuasiChar E := χ * (discriminantDet F E).compNorm * ν.character.compNorm
  have hval (u : Eˣ) (hu : u ∈ unitFiltration E j) :
      θ u = χ u * ν.character (normUnits F E u) := by
    have hn := boundary_norm_mem F E hdeg hres hchar h pi hpi hderiv j 0
      (by omega) (by omega) u hu
    change χ u * discriminantDet F E (normUnits F E u) * ν.character (normUnits F E u) = _
    rw [boundary_discriminant F E hchar _ hn, mul_one]
  have hν : QuasiCharTrivialOnUnitFiltration F ν.character (d+1) :=
    (ν.trivialOnUnitFiltration_iff _).mpr (by unfold d; omega)
  change IsMultiplicativeConductor E θ (j+1)
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro u hu
    have hn := boundary_norm_mem F E hdeg hres hchar h pi hpi hderiv (j+1) d
      (by omega) (by omega) u hu
    rw [hval u (unitFiltration_antitone E (by omega) hu), hν _ hn,
      hχ.trivial u (unitFiltration_antitone E (by omega) hu), one_mul]
  intro hvan
  by_cases hlo : 3*d < 2*h
  · have he : j = h := by unfold j S; omega
    apply hχ.not_trivialOnPredecessor
    intro u hu
    have hu' : u ∈ unitFiltration E j := by rwa [he]
    have hn := boundary_norm_mem F E hdeg hres hchar h pi hpi hderiv j d hd (by omega) u hu'
    have hv := hvan u hu'
    rwa [hval u hu', hν _ hn, mul_one] at hv
  have hne : 3*d ≠ 2*h := fun he => hp ⟨d, he.symm⟩
  have hj' : h+1 ≤ j := by unfold j S; omega
  have hsum : j + h = 3*d := by unfold j S; omega
  have hdpos : 0 < d := by omega
  -- In the large-twist range the trace of the j-th layer is exactly the d-th layer.
  have hvcond : ν.conductor ≤ d := by
    rw [← ν.trivialOnUnitFiltration_iff]
    intro v hv
    have htrace : (v : F) - 1 ∈ Algebra.trace F E '' (lattice E (j : ℤ) : Set E) := by
      rw [CubicTraceImage.trace_lattice_eq F E hdeg hres pi hpi ((h : ℤ)+2) hderiv,
        show ((j : ℤ) + ((h : ℤ)+2))/3 = d by omega]
      exact unit_displacement_mem F hdpos hv
    obtain ⟨x, hx, hxe⟩ := htrace
    let u := positiveUnitOfLattice E (by omega : 0 < j) ⟨x, hx⟩
    have hu : (u.val : E) = 1 + x := coe_positiveUnitOfLattice E _ _
    have hcomp := boundary_norm_error F E hdeg hres hchar h pi hpi hderiv j d hd ht
      u.val u.property
    rw [hu, add_sub_cancel_left, hxe, show 1 + ((v : F) - 1) = (v : F) by ring] at hcomp
    have hn := boundary_norm_mem F E hdeg hres hchar h pi hpi hderiv j 0
      (by omega) (by omega) u.val u.property
    have hdiv : normUnits F E u.val / v ∈ unitFiltration F (d+1) :=
      (div_mem_unitFiltration_iff_congruentAtDepth F (d+1) _ _
        (unitFiltration_le_unitGroup F 1 hn) (unitFiltration_le_unitGroup F d hv)).mpr
        ((congruentAtDepth_iff_sub_mem_lattice F _ _ _).mpr hcomp)
    have heq := hν _ hdiv
    rw [map_div, div_eq_one] at heq
    have hv' := hvan u.val u.property
    rwa [hval u.val u.property, hχ.trivial _ (unitFiltration_antitone E hj' u.property),
        one_mul, heq] at hv'
  have hd' : d = ν.conductor - 1 := rfl
  omega

/-- The boundary representation and its twists, including the wild
irreducibility arising from the Swan exponent prime to three. -/
theorem boundary_weil (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    let V := sigma F E χ
    Module.finrank ℂ V = 3 ∧ smooth F V ∧ Irreducible F V ∧ irreducibleOnWildInertia F V ∧
    (∀ g : W F, determinantCharacter V g =
      χ (Units.map (algebraMap F E).toMonoidHom (recMap F g))) ∧
    artinConductor F V = 2*h+3 ∧ swan F V = 2*h ∧
    ∀ ν : LocalQuasiCharData F,
      let T := twist V (lift F ν.character)
      let r := S (2*h) (ν.conductor-1)
      smooth F T ∧ Irreducible F T ∧ irreducibleOnWildInertia F T ∧
      artinConductor F T = r + 3 ∧ swan F T = r := by
  have hall := boundary_twistConductors F E hdeg hres hchar h hh hp pi hpi hderiv χ hχ
  have hc := CubicTraceImage.traceAddCharData_conductor F E hdeg hres h pi hpi hderiv ψ hψ
  have hi := irreducible_sigma F E hdeg (2*h) h χ hall
  have hd := finrank_sigma F E hdeg χ
  have hs := smooth_sigma F E χ
  obtain ⟨ha, hw⟩ := conductors_sigma F E hdeg hres (2*h) h (by omega) ψ hψ hc χ hall
  have hcop : (Module.finrank ℂ (sigma F E χ)).Coprime (swan F (sigma F E χ)) := by
    rw [hd, hw]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hp
  have hwi := irreducible_wild F _ ψ hs hi hcop 1 (by rw [hd, hchar, pow_one])
  refine ⟨hd, hs, hi, hwi, determinant_sigma F E hdeg χ, ha, hw, ?_⟩
  intro ν
  exact ⟨smooth_twist F _ _ hs, irreducible_twist F _ _ hi, irreducible_wild_twist F _ hwi _,
    conductors F E hdeg hres (2*h) h (by omega) ψ hψ hc χ hall ν⟩

end GL3LLC.CubicWeil
