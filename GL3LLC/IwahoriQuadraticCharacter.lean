import GL3LLC.AutomorphicCharacterModel

/-!
# The quadratic character of the even plane subgroup

On a positive Iwahori layer the quadratic truncation of the logarithm
has a multiplicative error given by half the commutator pairing. For the
adapted cubic basis this pairing is the alternating difference of the
rotated products of the two digits. In characteristic three the sum-zero
plane is its own annihilator. This proves the character and separation
assertions used in the Heisenberg argument of `lem:even-adapted-character-model`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriQuadraticCharacter

open GodementJacquet AutomorphicCubic AutomorphicGaussian Section17IwahoriPowers
open IwahoriUnits IwahoriDigits IwahoriPlane IwahoriGradedTrace
open CubicIwahoriBasis CubicResidueData CubicTwistResidue

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The quadratic formula, defined on all matrices in the group. -/
def phase (ψ : LocalAddCharData F) (B : Mat F) (g : Group3 F) : ℂˣ :=
  ψ.character ((B * (g.val - 1)).trace - (B * (g.val - 1) ^ 2).trace / 2)

private def pairing (ψ : LocalAddCharData F) (B : Mat F) (g k : Group3 F) : ℂˣ :=
  ψ.character (((B * ((g.val - 1) * (k.val - 1))).trace -
    (B * ((k.val - 1) * (g.val - 1))).trace) / 2)

private theorem square_remainder (h : ℕ) (hh : 0 < h) (g k : Group3 F)
    (hg : g ∈ U F (h : ℤ) (by omega)) (hk : k ∈ U F (h : ℤ) (by omega)) :
    InIwahoriPower F ((2 * h : ℕ) + 1 : ℤ)
      (((g * k).val - 1) ^ 2 - ((g.val - 1) + (k.val - 1)) ^ 2) := by
  have hX := (mem_U F _ _ g).mp hg
  have hY := (mem_U F _ _ k).mp hk
  have hZ := (mem_U F _ _ _).mp ((U F _ _).mul_mem hg hk)
  have hXY := IwahoriTraceDual.mul_mem F hX hY
  have h1 := inIwahoriPower_antitone F
    (show ((2 * h : ℕ) : ℤ) + 1 ≤ (h : ℤ) + h + h by omega)
    (IwahoriTraceDual.mul_mem F hXY hZ)
  have h2 := inIwahoriPower_antitone F
    (show ((2 * h : ℕ) : ℤ) + 1 ≤ (h : ℤ) + (h + h) by omega)
    (IwahoriTraceDual.mul_mem F (IwahoriUnits.add_mem F hX hY) hXY)
  convert IwahoriUnits.add_mem F h1 h2 using 1
  rw [Units.val_mul]
  noncomm_ring

/-- The group product contributes exactly half the alternating pairing.
All terms of degree at least three are killed by the conductor. -/
private theorem phase_product (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (h : ℕ) (hh : 0 < h) (B : Mat F)
    (hB : InIwahoriPower F (-((2 * h : ℕ) : ℤ)) B) (g k : Group3 F)
    (hg : g ∈ U F (h : ℤ) (by omega)) (hk : k ∈ U F (h : ℤ) (by omega)) :
    phase F ψ B (g * k) = phase F ψ B g * phase F ψ B k * pairing F ψ B g k := by
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h2])
  let X := g.val - 1
  let Y := k.val - 1
  let Z := (g * k).val - 1
  have he : ψ.character (-((B * (Z ^ 2 - (X + Y) ^ 2)).trace / 2)) = 1 := by
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    apply neg_mem_lattice F
    apply (div_mem_lattice_iff F 2 _ 0 1 h2).mpr
    exact lattice_antitone F (by omega) (IwahoriTraceDual.trace_mem F
      (IwahoriTraceDual.mul_mem F hB (square_remainder F h hh g k hg hk)))
  have hz : Z = X + Y + X * Y := by
    unfold X Y Z
    rw [Units.val_mul]
    noncomm_ring
  have hid : (B * Z).trace - (B * Z ^ 2).trace / 2 =
      ((B * X).trace - (B * X ^ 2).trace / 2 +
        ((B * Y).trace - (B * Y ^ 2).trace / 2)) +
        ((B * (X * Y)).trace - (B * (Y * X)).trace) / 2 +
        -((B * (Z ^ 2 - (X + Y) ^ 2)).trace / 2) := by
    rw [show B * Z = B * (X + Y + X * Y) by rw [hz]]
    simp only [pow_two, mul_sub, Matrix.trace_sub, mul_add, add_mul, Matrix.trace_add]
    field_simp
    ring
  change ψ.character ((B * Z).trace - (B * Z ^ 2).trace / 2) = _
  rw [hid, ContinuousAddChar.map_add_eq_mul, he, mul_one, ContinuousAddChar.map_add_eq_mul,
    ContinuousAddChar.map_add_eq_mul]
  rfl

private def rotatedProduct {R : Type} [CommRing R] (h : ℕ) (x y : Fin 3 → R) : R :=
  ∑ i, x (rotate h i) * y i

private def skew {R : Type} [CommRing R] (h : ℕ) (x y : Fin 3 → R) : R :=
  rotatedProduct h x y - rotatedProduct h y x

private def liftedProduct (h : ℕ) (x y : Fin 3 → ResidueField F) : ringOfIntegers F :=
  rotatedProduct h (teichmuller F ∘ x) (teichmuller F ∘ y)

private theorem product_error (h : ℕ) (x y : Fin 3 → ResidueField F)
    {A B C X Y : Mat F} (hA : InIwahoriPower F (h : ℤ) A)
    (hB : InIwahoriPower F (-((2 * h : ℕ) : ℤ)) B)
    (hC : InIwahoriPower F 1 (B * A ^ 2 - C))
    (hY : InIwahoriPower F (h : ℤ) Y)
    (hx : InIwahoriPower F ((h : ℤ) + 1) (X - A * diag F x))
    (hy : InIwahoriPower F ((h : ℤ) + 1) (Y - A * diag F y)) :
    InIwahoriPower F 1 (B * (X * Y) - C * (diag F (x ∘ rotate h) * diag F y)) := by
  have h1 := IwahoriTraceDual.mul_mem F hB (IwahoriTraceDual.mul_mem F hx hY)
  have h2 := IwahoriTraceDual.mul_mem F hB
    (IwahoriTraceDual.mul_mem F (scaled_digit_mem F hA x) hy)
  have h3 := IwahoriTraceDual.mul_mem F
    (IwahoriTraceDual.mul_mem F (IwahoriTraceDual.mul_mem F hB hA) (move_diag F h x hA))
    (diag_mem F y)
  have h4 := IwahoriTraceDual.mul_mem F hC
    (IwahoriTraceDual.mul_mem F (diag_mem F (x ∘ rotate h)) (diag_mem F y))
  rw [show -((2 * h : ℕ) : ℤ) + ((h : ℤ) + 1 + h) = 1 by omega] at h1
  rw [show -((2 * h : ℕ) : ℤ) + (h + ((h : ℤ) + 1)) = 1 by omega] at h2
  rw [show -((2 * h : ℕ) : ℤ) + h + ((h : ℤ) + 1) + 0 = 1 by omega] at h3
  rw [zero_add, add_zero] at h4
  simpa only [pow_two, sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel] using
    IwahoriUnits.add_mem F (IwahoriUnits.add_mem F h1 h2) (IwahoriUnits.add_mem F h3 h4)

private theorem product_trace (h : ℕ) (x y : Fin 3 → ResidueField F)
    {A B X Y : Mat F} (a : ResidueField F)
    (hA : InIwahoriPower F (h : ℤ) A)
    (hB : InIwahoriPower F (-((2 * h : ℕ) : ℤ)) B)
    (hC : InIwahoriPower F 1 (B * A ^ 2 - algebraMap F (Mat F) (teichmuller F a : F)))
    (hY : InIwahoriPower F (h : ℤ) Y)
    (hx : InIwahoriPower F ((h : ℤ) + 1) (X - A * diag F x))
    (hy : InIwahoriPower F ((h : ℤ) + 1) (Y - A * diag F y)) :
    (B * (X * Y)).trace - ((teichmuller F a * liftedProduct F h x y : ringOfIntegers F) : F)
      ∈ lattice F 1 := by
  have hd : (diag F (x ∘ rotate h) * diag F y).trace = (liftedProduct F h x y : F) := by
    simp only [diag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, liftedProduct,
      rotatedProduct, Fin.sum_univ_three, Function.comp_apply, Subring.coe_add, Subring.coe_mul]
  have he := IwahoriTraceDual.trace_mem F (product_error F h x y hA hB hC hY hx hy)
  rw [Matrix.trace_sub, ← Algebra.smul_def, Matrix.trace_smul, smul_eq_mul, hd] at he
  exact he

private theorem pairing_val (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (h : ℕ) (hh : 0 < h)
    (A B : Mat F) (a : ResidueField F)
    (hA : InIwahoriPower F (h : ℤ) A)
    (hB : InIwahoriPower F (-((2 * h : ℕ) : ℤ)) B)
    (hC : InIwahoriPower F 1 (B * A ^ 2 - algebraMap F (Mat F) (teichmuller F a : F)))
    (g k : Group3 F) (hg : g ∈ U F (h : ℤ) (by omega)) (hk : k ∈ U F (h : ℤ) (by omega))
    (x y : Fin 3 → ResidueField F)
    (hx : InIwahoriPower F ((h : ℤ) + 1) (g.val - 1 - A * diag F x))
    (hy : InIwahoriPower F ((h : ℤ) + 1) (k.val - 1 - A * diag F y)) :
    (pairing F ψ B g k : ℂ) = basePsi F ψ hψ (a * skew h x y / 2) := by
  have hxy := product_trace F h x y a hA hB hC (mem_U F _ _ k |>.mp hk) hx hy
  have hyx := product_trace F h y x a hA hB hC (mem_U F _ _ g |>.mp hg) hy hx
  let u := teichmuller F a * liftedProduct F h x y - teichmuller F a * liftedProduct F h y x
  have hu : (B * ((g.val - 1) * (k.val - 1))).trace -
      (B * ((k.val - 1) * (g.val - 1))).trace - (u : F) ∈ lattice F 1 := by
    convert sub_mem_lattice F hxy hyx using 1
    unfold u
    rw [show ∀ a b : ringOfIntegers F, ((a - b : ringOfIntegers F) : F) = (a : F) - b
      from fun _ _ => rfl]
    ring
  have hr : residueMap F u = a * skew h x y := by
    simp only [u, liftedProduct, skew, rotatedProduct, map_sub, map_mul, map_sum,
      Function.comp_apply, residueMap_teichmuller, mul_sub]
  unfold pairing
  rw [half_phase F ψ hψ hchar _ u hu, hr]

private def orientation (h : ℕ) : ResidueField F := if h % 3 = 1 then 1 else -1

/-- On restricting the second argument to the plane, the alternating
form factors through the sum of the coordinates of the first argument. -/
private theorem skew_plane (hchar : residueCharacteristic F = 3) (h : ℕ) (hnd : ¬ 3 ∣ h)
    (x : Fin 3 → ResidueField F) (y : Plane (ResidueField F)) :
    skew h x y.val = orientation F h * (∑ i, x i) * (y.val 0 - y.val 1) := by
  have hthree : (3 : ResidueField F) = 0 := by
    rw [← Nat.cast_three, ringChar.spec]
    change residueCharacteristic F ∣ 3
    rw [hchar]
  have hy2 : y.val 2 = -(y.val 0 + y.val 1) :=
    (neg_eq_of_add_eq_zero_right ((Fin.sum_univ_three y.val).symm.trans y.property)).symm
  simp only [skew, rotatedProduct, Fin.sum_univ_three]
  rcases (show h % 3 = 1 ∨ h % 3 = 2 by omega) with hmod | hmod
  · rw [show rotate h 0 = 2 by simp [rotate, hmod],
      show rotate h 1 = 0 by simp [rotate, hmod],
      show rotate h 2 = 1 by simp [rotate, hmod], hy2, orientation, if_pos hmod]
    linear_combination (x 0 * y.val 1 - x 1 * y.val 0) * hthree
  · rw [show rotate h 0 = 1 by simp [rotate, hmod],
      show rotate h 1 = 2 by simp [rotate, hmod],
      show rotate h 2 = 0 by simp [rotate, hmod], hy2, orientation, if_neg (by omega)]
    linear_combination (x 1 * y.val 0 - x 0 * y.val 1) * hthree

private theorem separate_digit (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (h : ℕ) (hnd : ¬ 3 ∣ h)
    (a : ResidueField F) (ha : a ≠ 0) (x : Fin 3 → ResidueField F) (hx : ∑ i, x i ≠ 0) :
    ∃ y : Plane (ResidueField F),
      basePsi F ψ hψ (a * skew h x y.val / 2) ≠ basePsi F ψ hψ (a * skew h y.val x / 2) := by
  obtain ⟨u, hu⟩ : ∃ u, basePsi F ψ hψ u ≠ 1 := by
    by_contra! he
    exact basePsi_ne_one F ψ hψ (AddChar.ext _ _ he)
  let d := a * orientation F h * (∑ i, x i)
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero ha (by unfold orientation; split <;> simp)) hx
  let v := u / d
  let y : Plane (ResidueField F) := ⟨![v, 0, -v], by rw [Fin.sum_univ_three]; simp⟩
  have ht : a * skew h x y.val = u := by
    rw [skew_plane F hchar h hnd x y, show y.val 0 - y.val 1 = v by simp [y],
      ← mul_assoc, ← mul_assoc]
    exact mul_div_cancel₀ _ hd
  have hs : skew h y.val x = -skew h x y.val := (neg_sub _ _).symm
  refine ⟨y, fun he => hu ?_⟩
  rw [hs, mul_neg, ht, neg_div] at he
  have h2 : (2 : ResidueField F) ≠ 0 := by
    apply Ring.two_ne_zero
    change residueCharacteristic F ≠ 2
    omega
  calc
    basePsi F ψ hψ u = basePsi F ψ hψ (u / 2) * basePsi F ψ hψ (u / 2) := by
      rw [← AddChar.map_add_eq_mul, ← two_mul, mul_div_cancel₀ _ h2]
    _ = basePsi F ψ hψ (-(u / 2)) * basePsi F ψ hψ (u / 2) := congrArg (· * _) he
    _ = 1 := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- Conjugation by a member of the same positive layer fixes the digit. -/
private theorem conj_digit (h : ℕ) (hh : 0 < h) (A : Mat F)
    (g k : Group3 F) (hg : g ∈ U F (h : ℤ) (by omega)) (hk : k ∈ U F (h : ℤ) (by omega))
    (y : Fin 3 → ResidueField F)
    (hy : InIwahoriPower F ((h : ℤ) + 1) (k.val - 1 - A * diag F y)) :
    InIwahoriPower F ((h : ℤ) + 1) ((g * k * g⁻¹).val - 1 - A * diag F y) := by
  have hX := (mem_U F _ _ g).mp hg
  have hY := (mem_U F _ _ k).mp hk
  have hgi := (mem_U F _ _ _).mp ((U F _ _).inv_mem hg)
  have hcomm : (g.val - 1) * (k.val - 1) - (k.val - 1) * (g.val - 1) =
      g.val * k.val - k.val * g.val := by noncomm_ring
  have hm := IwahoriTraceDual.mul_mem F
    (IwahoriUnits.sub_mem F (IwahoriTraceDual.mul_mem F hX hY) (IwahoriTraceDual.mul_mem F hY hX))
    (order_of_sub_one F (by omega) hgi)
  rw [hcomm, sub_mul, mul_assoc k.val, Units.mul_inv, mul_one] at hm
  have hz := inIwahoriPower_antitone F (show (h : ℤ) + 1 ≤ h + h + (0 : ℤ) by omega) hm
  convert IwahoriUnits.add_mem F hz hy using 1
  simp only [Units.val_mul]
  abel

private theorem plane_mul (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (h : ℕ) (hh : 0 < h) (hnd : ¬ 3 ∣ h)
    (A B : Mat F) (a : ResidueField F)
    (hA : InIwahoriPower F (h : ℤ) A)
    (hB : InIwahoriPower F (-((2 * h : ℕ) : ℤ)) B)
    (hC : InIwahoriPower F 1 (B * A ^ 2 - algebraMap F (Mat F) (teichmuller F a : F)))
    (g k : Group3 F) (hg : g ∈ K F (h : ℤ) (by omega) A hA)
    (hk : k ∈ K F (h : ℤ) (by omega) A hA) :
    phase F ψ B (g * k) = phase F ψ B g * phase F ψ B k := by
  obtain ⟨x, hx⟩ := (mem_K_iff_sub F _ _ _ _ g).mp hg
  obtain ⟨y, hy⟩ := (mem_K_iff_sub F _ _ _ _ k).mp hk
  have hgU := K_le_U F _ _ _ _ hg
  have hkU := K_le_U F _ _ _ _ hk
  have hp : pairing F ψ B g k = 1 := by
    apply Units.ext
    rw [pairing_val F ψ hψ hchar h hh A B a hA hB hC g k hgU hkU x.val y.val hx hy,
      skew_plane F hchar h hnd x.val y, x.property, mul_zero, zero_mul, mul_zero,
      zero_div, AddChar.map_zero_eq_one, Units.val_one]
  rw [phase_product F ψ hψ hchar h hh B hB g k hgU hkU, hp, mul_one]

private theorem plane_separates (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (h : ℕ) (hh : 0 < h) (hnd : ¬ 3 ∣ h)
    (A B : Mat F) (a : ResidueField F) (ha : a ≠ 0)
    (hA : InIwahoriPower F (h : ℤ) A)
    (hB : InIwahoriPower F (-((2 * h : ℕ) : ℤ)) B)
    (hC : InIwahoriPower F 1 (B * A ^ 2 - algebraMap F (Mat F) (teichmuller F a : F)))
    (g : Group3 F) (hg : g ∈ U F (h : ℤ) (by omega))
    (hnot : g ∉ K F (h : ℤ) (by omega) A hA)
    (x : Fin 3 → ResidueField F)
    (hx : InIwahoriPower F ((h : ℤ) + 1) (g.val - 1 - A * diag F x)) :
    ∃ k ∈ K F (h : ℤ) (by omega) A hA, g * k * g⁻¹ ∈ K F (h : ℤ) (by omega) A hA ∧
      phase F ψ B (g * k * g⁻¹) ≠ phase F ψ B k := by
  have hxsum : ∑ i, x i ≠ 0 :=
    fun hs => hnot ((mem_K_iff_sub F _ _ _ _ g).mpr ⟨⟨x, hs⟩, hx⟩)
  obtain ⟨y, hsep⟩ := separate_digit F ψ hψ hchar h hnd a ha x hxsum
  let k := IwahoriCosets.rep F (h : ℤ) (by omega) A hA y.val
  have hk := rep_mem_K F (h : ℤ) (by omega) A hA y
  have hkU := K_le_U F _ _ _ _ hk
  have hy : InIwahoriPower F ((h : ℤ) + 1) (k.val - 1 - A * diag F y.val) :=
    (rep_inv_mul_mem_iff F (h : ℤ) (by omega) A hA y.val k).mp (by simp [k])
  let z := g * k * g⁻¹
  have hz := conj_digit F h hh A g k hg hkU y.val hy
  have hzK : z ∈ K F (h : ℤ) (by omega) A hA :=
    (mem_K_iff_sub F _ _ _ _ z).mpr ⟨y, hz⟩
  have hzU := K_le_U F _ _ _ _ hzK
  refine ⟨k, hk, hzK, fun he => hsep ?_⟩
  have hp : pairing F ψ B g k = pairing F ψ B z g := by
    have hprod := phase_product F ψ hψ hchar h hh B hB z g hzU hg
    rw [show z * g = g * k from inv_mul_cancel_right _ _, he, mul_comm (phase F ψ B k),
      phase_product F ψ hψ hchar h hh B hB g k hg hkU] at hprod
    exact mul_left_cancel hprod
  rw [← pairing_val F ψ hψ hchar h hh A B a hA hB hC g k hg hkU x y.val hx hy,
    ← pairing_val F ψ hψ hchar h hh A B a hA hB hC z g hzU hg y.val x hz hx, hp]

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (h : ℕ) (hh : 0 < h) (hnd : ¬ 3 ∣ h)
  (β : E) (hβ : ord E β = ((-((2 * h : ℕ) : ℤ)) : WithTop ℤ))

include hβ in
private theorem cubic_data :
    let A := emb F E hdeg hres pi hpi ((pi : E) ^ h)
    let B := emb F E hdeg hres pi hpi β
    InIwahoriPower F (-((2 * h : ℕ) : ℤ)) B ∧
      ∃ a : ResidueField F, a ≠ 0 ∧
        InIwahoriPower F 1 (B * A ^ 2 - algebraMap F (Mat F) (teichmuller F a : F)) := by
  intro A B
  let u := leadingUnit E pi hpi (2 * h) β hβ
  let a := (commonResidue F E hdeg hres).symm (residueMap E u)
  refine ⟨(emb_mem_iff F E hdeg hres pi hpi _ _).mpr ((mem_lattice E).mpr hβ.ge), a, ?_, ?_⟩
  · have hu : residueMap E u ≠ 0 := by
      intro hu
      have he := (residueMap_eq_zero_iff E u).mp hu
      change β * (pi : E) ^ (2 * h) ∈ lattice E 1 at he
      rw [mem_lattice, ord_mul, hβ, ord_pow, ord_uniformizer E hpi] at he
      change ((1 : ℤ) : WithTop ℤ) ≤ ((-((2 * h : ℕ) : ℤ) : ℤ) : WithTop ℤ) +
        (2 * h) • ((1 : ℤ) : WithTop ℤ) at he
      rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul,
        mul_one, neg_add_cancel] at he
      omega
    exact (map_ne_zero_iff _ (commonResidue F E hdeg hres).symm.injective).mpr hu
  · have he := emb_sub_scalar F E hdeg hres pi hpi u
    change InIwahoriPower F 1 (emb F E hdeg hres pi hpi (β * (pi : E) ^ (2 * h)) -
      algebraMap F (Mat F) (teichmuller F a : F)) at he
    rw [Nat.mul_comm 2 h, pow_mul, map_mul, map_pow] at he
    exact he

include hψ hchar hnd hβ in
/-- The quadratic formula is multiplicative on the preimage of the sum-zero plane. -/
theorem phase_mul (g k : Group3 F) (hg : g ∈ planeGroup F E hdeg hres pi hpi h hh)
    (hk : k ∈ planeGroup F E hdeg hres pi hpi h hh) :
    phase F ψ (emb F E hdeg hres pi hpi β) (g * k) =
      phase F ψ (emb F E hdeg hres pi hpi β) g * phase F ψ (emb F E hdeg hres pi hpi β) k := by
  obtain ⟨hB, a, _, hC⟩ := cubic_data F E hdeg hres pi hpi h β hβ
  exact plane_mul F ψ hψ hchar h hh hnd _ _ a
    (pow_mem F E hdeg hres pi hpi h) hB hC g k hg hk

/-- The character of the plane subgroup at an even level. -/
def character : planeGroup F E hdeg hres pi hpi h hh →* ℂˣ :=
  MonoidHom.mk' (fun g => phase F ψ (emb F E hdeg hres pi hpi β) g.val)
    (fun g k => phase_mul F E hdeg hres pi hpi ψ hψ hchar h hh hnd β hβ
      g.val k.val g.property k.property)

@[simp] theorem character_apply (g : planeGroup F E hdeg hres pi hpi h hh) :
    character F E hdeg hres pi hpi ψ hψ hchar h hh hnd β hβ g =
      phase F ψ (emb F E hdeg hres pi hpi β) g.val := rfl

/-- The positive layer normalizes the plane subgroup. -/
theorem conj_mem (g k : Group3 F) (hg : g ∈ U F (h : ℤ) (by omega))
    (hk : k ∈ planeGroup F E hdeg hres pi hpi h hh) :
    g * k * g⁻¹ ∈ planeGroup F E hdeg hres pi hpi h hh := by
  obtain ⟨y, hy⟩ := (mem_K_iff_sub F _ _ _ _ k).mp hk
  exact (mem_K_iff_sub F _ _ _ _ _).mpr
    ⟨y, conj_digit F h hh _ g k hg (K_le_U F _ _ _ _ hk) y.val hy⟩

include hψ hchar hnd hβ in
/-- Every element of the layer outside the plane changes the value of the
quadratic character on some member of the plane under conjugation. -/
theorem nondegenerate (g : Group3 F) (hg : g ∈ U F (h : ℤ) (by omega))
    (hnot : g ∉ planeGroup F E hdeg hres pi hpi h hh) :
    ∃ k ∈ planeGroup F E hdeg hres pi hpi h hh,
      g * k * g⁻¹ ∈ planeGroup F E hdeg hres pi hpi h hh ∧
      phase F ψ (emb F E hdeg hres pi hpi β) (g * k * g⁻¹) ≠
        phase F ψ (emb F E hdeg hres pi hpi β) k := by
  have hpow : ord E ((pi : E) ^ h) = ((h : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer E hpi]
    simp
  obtain ⟨x, hx⟩ := (exists_unique_emb_digit F E hdeg hres pi hpi _ hpow (g.val - 1) hg).exists
  obtain ⟨hB, a, ha, hC⟩ := cubic_data F E hdeg hres pi hpi h β hβ
  exact plane_separates F ψ hψ hchar h hh hnd _ _ a ha
    (pow_mem F E hdeg hres pi hpi h) hB hC g hg hnot x hx

end

end GL3LLC.IwahoriQuadraticCharacter
