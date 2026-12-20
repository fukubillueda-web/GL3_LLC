import GL3LLC.LocalRamStationary
import GL3LLC.LocalRamOrbit

/-!
# The permutation determinant and the induction constant

The coordinates on the three embeddings give the sign on inertia
and Frobenius. Deligne–Henniart evaluates the twist of
a tame virtual representation by a wild line. Applying it to a probe of
Swan one computes the induction constant, in particular for dyadic fields
and for nonnormal extensions.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam

open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open LocalWeil CubicInductionConstant EpsilonPower

noncomputable section

open FiniteGaloisRepresentations MonomialInduction
open scoped Classical LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

/-- Terms of degree 2 through p−1 of DH81 §0.2. The empty sum at p = 2
is zero. -/
def expTail (x : F) :=
  ∑ j ∈ Finset.range (residueCharacteristic F - 2), x^(j+2) / (Nat.factorial (j+2):F)

namespace ClassicalInput

/-- Deligne–Henniart (1981), *Sur la variation, par torsion, des
constantes locales*, §0.2 and §§0.6–0.7 (pp. 91–93), Th. 4.6 and
Lemma 4.7 (p. 110).
Take the tame permutation representation minus its dimension, and a
wild quasi-character of Swan d. The strict break bound is 0 < d/2.
On the line use the truncated exponential of §0.2. An unramified
parameter shift does not change its value on the indicated units. -/
axiom variation (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hpos : 0 < d)
    (ht : ∀ g ∈ wildInertia F, ∀ y : Points F E, g.val • y = y)
    (g : W F) (hc : ∀ v : Fˣ, ∀ x ∈ lattice F ((d/2+1:ℕ):ℤ),
      (v:F) = 1+x+expTail F x → ν.character v = ψ.character ((recMap F g:F)*x))
    (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (twist (induced F E 1) (lift F ν.character)) ψ s =
      (determinantCharacter (induced F E 1) g : ℂ)⁻¹ *
        lineEpsilon F ν ψ Γ s ^ Module.finrank F E

end ClassicalInput

/-- The higher terms of the truncated exponential are in the conductor
ideal at the stationary depth. No denominator divisible by p occurs. -/
private theorem expTail_mem (d : ℕ) (x : F) (hx : x ∈ lattice F ((d/2+1:ℕ):ℤ)) :
    expTail F x ∈ lattice F ((d+1:ℕ):ℤ) := by
  have hf (j : ℕ) (hj : j < residueCharacteristic F) :
      ord F (Nat.factorial j:F) = 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ,Nat.cast_mul,ord_mul,ih (by omega),
        ord_natCast_eq_zero_of_lt_residueCharacteristic F (by omega) hj,zero_add]
  apply (lattice F ((d+1:ℕ):ℤ)).sum_mem
  intro j hj
  rw [Finset.mem_range] at hj
  rw [div_mem_lattice_iff F _ _ _ _ (hf _ (by omega)),pow_add,pow_two]
  have h₀ : x ^ j ∈ lattice F 0 := (mem_lattice_zero_iff F).mpr
    ((ringOfIntegers F).pow_mem ((mem_lattice_zero_iff F).mp (lattice_antitone F (by omega) hx)) _)
  exact lattice_antitone F (by omega) (mul_mem_lattice F h₀ (mul_mem_lattice F hx hx))

private theorem truncated (ψ : LocalAddCharData F) (ν : LocalQuasiCharData F)
    (d : ℕ) (hd : ν.conductor = d+1) (c : F) (hc : TwistCoefficient F ψ ν c)
    (v : Fˣ) (x : F) (hx : x ∈ lattice F ((d/2+1:ℕ):ℤ)) (hv : (v:F) = 1+x+expTail F x) :
    ν.character v = ψ.character (c*x) := by
  have hy := expTail_mem F d x hx
  let w := principalUnitOf F (d/2) x hx
  have hw : w ∈ unitFiltration F (d/2+1) := principalUnitOf_mem F _ _ hx
  have hw' : (w:F) = 1+x := rfl
  have hu : v ∈ unitFiltration F (d/2+1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice,hv,add_assoc,add_sub_cancel_left]
    exact add_mem_lattice F hx (lattice_antitone F (by omega) hy)
  have hvw : v/w ∈ unitFiltration F ν.conductor := by
    rw [hd,div_mem_unitFiltration_iff_congruentAtDepth F _ _ _
      (unitFiltration_le_unitGroup F _ hu) (unitFiltration_le_unitGroup F _ hw),
      congruentAtDepth_iff_sub_mem_lattice,hv,hw',add_sub_cancel_left]
    exact hy
  have he := ν.isConductor.trivial _ hvw
  rw [map_div,div_eq_one] at he
  rw [he,hc.2 _ (by rw [hd,Nat.add_sub_cancel];exact hw),hw',add_sub_cancel_left]

/-- Sign of the action on the three embeddings. -/
def sign (q : ℕ) : ℂ := if q % 3 = 1 then 1 else -1

theorem sign_sq (q : ℕ) : sign q ^ 2 = 1 := by unfold sign; split <;> norm_num

theorem sign_inv (q : ℕ) : (sign q)⁻¹ = sign q := by unfold sign; split <;> simp

theorem sign_cube (q : ℕ) : sign q ^ 3 = sign q := by
  rw [pow_succ,sign_sq,one_mul]

theorem card_mod (ht : ¬ residueCharacteristic F ∣ 3) :
    residueCard F % 3 = 1 ∨ residueCard F % 3 = 2 := by
  letI := residueFieldFintype F
  obtain ⟨n,hp,hq⟩ := FiniteField.card (ResidueField F) (residueCharacteristic F)
  have h : ¬ 3 ∣ residueCard F := by
    intro h
    change 3 ∣ Fintype.card (ResidueField F) at h
    rw [hq] at h
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h)
    exact ht (dvd_of_eq e.symm)
  omega

private theorem translation (a : ZMod 3) :
    (Equiv.addLeft a).sign = 1 := by
  have h3 : (Equiv.addLeft a) ^ (3:ℕ) = 1 := by
    apply Equiv.ext
    intro x
    change a + (a + (a + x)) = x
    rw [← add_assoc, ← add_assoc, show a + a + a = 3*a by ring,
      show (3:ZMod 3) = 0 by decide, zero_mul,zero_add]
  have h := congrArg Equiv.Perm.sign h3
  rw [map_pow,pow_succ,Int.units_sq,one_mul,map_one] at h
  exact h

private theorem affine {X : Type} [Fintype X] (e : X ≃ ZMod 3) (a : ZMod 3)
    (q d : ℕ) (hq : q % 3 = 1 ∨ q % 3 = 2) (p : Equiv.Perm X)
    (hp : ∀ z, e (p z) = a + (q : ZMod 3)^d * e z) :
    ((p.sign : ℤ) : ℂ) = sign q ^ d := by
  let r : Equiv.Perm (ZMod 3) := if q % 3 = 1 then 1 else Equiv.swap 1 2
  have hr (z : ZMod 3) : r z = (q:ZMod 3) * z := by
    rw [← ZMod.natCast_mod q 3]
    unfold r
    rcases hq with h | h
    · simp [h]
    · rw [h,if_neg (by decide)]
      exact (by decide : ∀ x : ZMod 3, Equiv.swap 1 2 x = ((2:ℕ):ZMod 3)*x) z
  have hpow (n : ℕ) (z : ZMod 3) : (r^n) z = (q:ZMod 3)^n * z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,hr,ih,pow_succ',mul_assoc]
  have he : p.sign = (Equiv.addLeft a * r^d).sign := by
    apply Equiv.Perm.sign_eq_sign_of_equiv _ _ e
    intro z
    rw [hp, Equiv.Perm.mul_apply,hpow]
    rfl
  have hs : ((r.sign : ℤ):ℂ) = sign q := by
    unfold r sign
    split
    · simp
    · rw [Equiv.Perm.sign_swap (by decide : (1 : ZMod 3) ≠ 2)]
      simp
  rw [he,map_mul,translation,one_mul,map_pow,Units.val_pow_eq_pow_val,Int.cast_pow,hs]

variable (hdeg : Module.finrank F E = 3) (he : ramificationIndex F E = 3)
  (ht : ¬ residueCharacteristic F ∣ 3)
include hdeg he ht

private theorem determinant_action (g : W F) (d : ℕ)
    (hg : ∀ z : AlgebraicClosure F, z^3 = 1 → g.val z = z ^ (residueCard F ^ d)) :
    (discriminantDet F E (recMap F g) : ℂ) = sign (residueCard F) ^ d := by
  obtain ⟨e,a,h⟩ := Orbit.affine F E hdeg he ht g (residueCard F ^ d) hg
  rw [←lift_apply,←sign_eq_lift_det,permutationSign_apply]
  simp only [Nat.cast_pow] at h
  exact affine e a _ d (card_mod F ht) _ h

theorem determinant_unit (u : Fˣ) (hu : u ∈ unitGroup F) :
    discriminantDet F E u = 1 := by
  obtain ⟨g,rfl⟩ := (reciprocity F).1 u
  have hi := (mem_inertia_iff_recMap_mem_unitGroup F g).mpr hu
  apply Units.ext
  rw [determinant_action F E hdeg he ht g 0,pow_zero,Units.val_one]
  intro z hz
  rw [pow_zero,pow_one]
  exact hi.1 z ⟨3,((residueCharacteristic_prime F).coprime_iff_not_dvd.mpr ht).symm,hz⟩

private theorem inverse_uniformizer :
    ∃ t : Fˣ, unitOrder F t = -1 ∧
      (discriminantDet F E t:ℂ) = sign (residueCard F) := by
  obtain ⟨τ,hτ⟩ := (frobenius_degree F).1
  have hv := determinant_action F E hdeg he ht τ 1 (by
    intro z hz
    rw [pow_one]
    exact hτ z ⟨3,((residueCharacteristic_prime F).coprime_iff_not_dvd.mpr ht).symm,hz⟩)
  rw [pow_one] at hv
  rcases Orbit.order_frobenius F τ hτ with h|h
  · refine ⟨(recMap F τ)⁻¹,by rw [IwahoriNormalizer.order_inv,h],?_⟩
    rw [map_inv,Units.val_inv_eq_inv_val,hv,sign_inv]
  · exact ⟨_,h,hv⟩

theorem determinant (u : Fˣ) (d : ℕ) (hu : ord F (u:F) = ((-(d:ℤ)):WithTop ℤ)) :
    (discriminantDet F E u : ℂ) = sign (residueCard F) ^ d := by
  obtain ⟨t,ht',hv⟩ := inverse_uniformizer F E hdeg he ht
  have hunit : u / (t^d) ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,
      ord_div,hu,ord_pow,ord_coe_eq_unitOrder,ht',←WithTop.coe_nsmul,nsmul_eq_mul,
      ←WithTop.LinearOrderedAddCommGroup.coe_neg,←WithTop.LinearOrderedAddCommGroup.coe_sub,
      WithTop.coe_eq_zero]
    ring
  have h := determinant_unit F E hdeg he ht _ hunit
  rw [map_div,div_eq_one,map_pow] at h
  rw [h,Units.val_pow_eq_pow_val,hv]

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
include hψ

theorem wild_permutation (ν : LocalQuasiCharData F) (d : ℕ)
    (hd : ν.conductor = d+1) (hdp : 0 < d) (u : Fˣ)
    (hu : TwistCoefficient F ψ ν (u:F))
    (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (induced F E (ν.character.compNorm)) ψ s =
    sign (residueCard F) ^ d * lineEpsilon F ν ψ Γ s ^ 3 := by
  obtain ⟨g,hg⟩ := (reciprocity F).1 u
  have hm : ∀ v : Fˣ, ∀ y ∈ lattice F ((d/2+1:ℕ):ℤ),
      (v:F) = 1+y+expTail F y → ν.character v = ψ.character ((recMap F g:F)*y) := by
    rw [hg]
    exact truncated F ψ ν d hd (u:F) hu
  have hw := wild_fixes_points F E (by rwa [hdeg])
  have hv := ClassicalInput.variation F E ψ hψ ν d hd hdp hw g hm Γ s
  have hvu := (hu.1.resolve_left (fun h => u.ne_zero h.2)).2
  rw [hd,Nat.add_sub_cancel] at hvu
  have h1 : (1 : ContinuousQuasiChar E) * ν.character.compNorm =
      (ν.character.compNorm : ContinuousQuasiChar E) := by
    ext u : 1
    rw [ContinuousQuasiChar.mul_apply]
    exact one_mul _
  rw [CyclicHighNorm.twist_epsilon F E ψ ν 1 s,h1,determinant_induced,
    hg, show (1 : ContinuousQuasiChar E) (Units.map (algebraMap F E).toMonoidHom u) = 1 from rfl,
    mul_one,hdeg,determinant F E hdeg he ht u d hvu,
    ← inv_pow,sign_inv] at hv
  exact hv

/-- The conductor-one probe (Swan convention) has a one-term stationary
sum both over F and over E. Hence its two rank-one sums cancel from the
variation formula. -/
theorem induction_constant :
    (langlandsConstant F E ψ : ℂ) = sign (residueCard F) := by
  obtain ⟨c,hc⟩ := exists_ord_eq F (-1)
  let u := Units.mk0 c ((ord_ne_top_iff F).mp (by rw [hc];simp))
  obtain ⟨χ,hχ,hl⟩ := Section17LoweringUnitLayer.exists_lowering_character
    1 (by decide) ψ.character (hψ ▸ ψ.isConductor) c (by simpa using hc)
  let ν : LocalQuasiCharData F := ⟨χ,2,hχ⟩
  have hu : TwistCoefficient F ψ ν (u:F) := by
    unfold TwistCoefficient
    dsimp only [ν]
    refine ⟨Or.inr ⟨by decide,by simpa [u] using hc⟩,?_⟩
    simpa [u] using hl
  have hE := trace_conductor F E (by rwa [hdeg]) ψ hψ
  obtain ⟨hμ,htw⟩ := TameHighNorm.high_norm F E 3 he ψ hE ν 1 rfl (by decide) u hu
  let μ : LocalQuasiCharData E := ⟨ν.character.compNorm,4,hμ⟩
  let z : Eˣ := Units.map (algebraMap F E).toMonoidHom u
  have hz : TwistCoefficient E (traceAddCharData F E ψ) μ (z:E) := htw μ rfl
  obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma F ν ψ) := AdmissibleGamma.exists_admissible
  obtain ⟨Γ'⟩ : Nonempty (AdmissibleGamma E μ (traceAddCharData F E ψ)) :=
    AdmissibleGamma.exists_admissible
  have hn : normUnits F E z = u^3 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,← hdeg]
    exact Algebra.norm_algebraMap (R:=F) (S:=E) (u:F)
  have htψ : (traceAddCharData F E ψ).character (z:E) = ψ.character (u:F)^3 := by
    change ψ.character (Algebra.trace F E (algebraMap F E (u:F))) = _
    rw [Algebra.trace_algebraMap,hdeg]
    exact AddChar.map_nsmul_eq_pow ψ.character.toAddChar _ _
  have hv : μ.character z = ν.character u ^ 3 := by
    change ν.character (normUnits F E z) = _
    rw [hn,map_pow]
  have h := wild_permutation F E hdeg he ht ψ hψ ν 1 rfl (by decide) u hu Γ (1/2)
  change epsilon F (induced F E μ.character) ψ _ = _ at h
  have hord : ord E (z:E) = ((-(3:ℤ)):WithTop ℤ) :=
    (hz.1.resolve_left (fun h => z.ne_zero h.2)).2
  rw [epsilon_induced F E ψ μ Γ',lineEpsilon_half,lineEpsilon_half,
    stationary_odd F ψ hψ ν 1 rfl (by decide) u (by simpa [u] using hc) (by simpa [ν] using hu.2),
    stationary_odd E _ hE μ 3 rfl (by decide) z hord (by simpa [μ] using hz.2),
    term,term, Units.val_one, Units.val_one,mul_one,mul_one,mul_one,mul_one,hv,htψ,
    Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,← inv_pow,← mul_pow,pow_one] at h
  exact mul_right_cancel₀ (pow_ne_zero _ (mul_ne_zero (inv_ne_zero (Units.ne_zero _))
    (Units.ne_zero _))) h

end

end GL3LLC.LocalRam
