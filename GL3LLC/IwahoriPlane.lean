import GL3LLC.IwahoriCosets
import GL3LLC.IwahoriGradedTrace
import GL3LLC.AutomorphicGaussian

/-!
# The plane subgroup at even depth

On each positive graded Iwahori layer, multiplication of representatives
adds their diagonal residues. The sum-zero plane therefore determines a
subgroup. In residue characteristic three the scalar diagonal belongs to
this plane, which gives the intersection used for the even core integral.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriPlane

open Section17IwahoriPowers IwahoriUnits IwahoriDigits IwahoriCosets
open AutomorphicGaussian CubicIwahoriBasis CubicResidueData

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

@[simp]
theorem diag_zero : diag F 0 = 0 := by
  ext i j
  simp [diag, Matrix.diagonal_apply]

/-- The Teichmüller diagonal is additive modulo the radical. -/
theorem diag_add_error (x y : Fin 3 → ResidueField F) :
    InIwahoriPower F 1 (diag F x + diag F y - diag F (x + y)) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.sub_apply, Matrix.add_apply, diag, Matrix.diagonal_apply_eq,
      Pi.add_apply, entryDepth_one, le_refl, if_true]
    apply (residueMap_eq_residueMap_iff F (teichmuller F (x i) + teichmuller F (y i))
      (teichmuller F (x i + y i))).mp
    simp
  · simp [diag, Matrix.diagonal_apply_ne _ hij]

section Plane

variable (r : ℤ) (hr : 0 < r) (A : Matrix (Fin 3) (Fin 3) F) (hA : InIwahoriPower F r A)

theorem rep_inv_mul_mem_iff (x : Fin 3 → ResidueField F)
    (g : Matrix.GeneralLinearGroup (Fin 3) F) :
    (rep F r hr A hA x)⁻¹ * g ∈ U F (r + 1) (by omega) ↔
      InIwahoriPower F (r + 1) (g.val - 1 - A * diag F x) := by
  rw [inv_mul_mem_iff F r hr (rep_mem F r hr A hA x), rep_val, sub_add_eq_sub_sub]

private theorem mem_of_digit {x : Fin 3 → ResidueField F}
    {g : Matrix.GeneralLinearGroup (Fin 3) F}
    (hg : (rep F r hr A hA x)⁻¹ * g ∈ U F (r + 1) (by omega)) :
    g ∈ U F r hr := by
  have he := U_antitone F hr (by omega : 0 < r + 1) (by omega) hg
  simpa only [mul_inv_cancel_left] using (U F r hr).mul_mem (rep_mem F r hr A hA x) he

/-- Products in the positive layer have the sum of the two digits.
The cross term is already in the next layer. -/
theorem mul_digit {x y : Fin 3 → ResidueField F}
    {g k : Matrix.GeneralLinearGroup (Fin 3) F}
    (hg : (rep F r hr A hA x)⁻¹ * g ∈ U F (r + 1) (by omega))
    (hk : (rep F r hr A hA y)⁻¹ * k ∈ U F (r + 1) (by omega)) :
    (rep F r hr A hA (x + y))⁻¹ * (g * k) ∈ U F (r + 1) (by omega) := by
  have hg' := (mem_U F r hr g).mp (mem_of_digit F r hr A hA hg)
  have hk' := (mem_U F r hr k).mp (mem_of_digit F r hr A hA hk)
  have hcross := inIwahoriPower_antitone F (show r + 1 ≤ r + r by omega)
    (IwahoriTraceDual.mul_mem F hg' hk')
  have hadd := IwahoriTraceDual.mul_mem F hA (diag_add_error F x y)
  rw [rep_inv_mul_mem_iff] at hg hk ⊢
  convert IwahoriUnits.add_mem F (IwahoriUnits.add_mem F hg hk)
    (IwahoriUnits.add_mem F hcross hadd) using 1
  rw [Units.val_mul]
  noncomm_ring

/-- The subgroup of the `r`th Iwahori layer whose digits lie in the
sum-zero plane. -/
def K : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {g | ∃ x : Plane (ResidueField F),
    (rep F r hr A hA x.val)⁻¹ * g ∈ U F (r + 1) (by omega)}
  one_mem' := by
    refine ⟨⟨0, by simp⟩, ?_⟩
    rw [rep_inv_mul_mem_iff]
    intro i j
    simp
  mul_mem' := by
    rintro g k ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨⟨x.val + y.val, by simp [Finset.sum_add_distrib, x.property, y.property]⟩,
      mul_digit F r hr A hA hx hy⟩
  inv_mem' := by
    rintro g ⟨x, hx⟩
    let y : Plane (ResidueField F) := ⟨-x.val, by simp [Finset.sum_neg_distrib, x.property]⟩
    let k := rep F r hr A hA y.val
    have hk : (rep F r hr A hA y.val)⁻¹ * k ∈ U F (r + 1) (by omega) := by simp [k]
    have he := mul_digit F r hr A hA hx hk
    rw [rep_inv_mul_mem_iff, show x.val + y.val = 0 from add_neg_cancel _, diag_zero,
      mul_zero, sub_zero] at he
    have hprod : g * k ∈ U F (r + 1) (by omega) := he
    exact ⟨y, by simpa only [mul_inv_rev] using (U F (r + 1) (by omega)).inv_mem hprod⟩

theorem mem_K (g : Matrix.GeneralLinearGroup (Fin 3) F) :
    g ∈ K F r hr A hA ↔ ∃ x : Plane (ResidueField F),
      (rep F r hr A hA x.val)⁻¹ * g ∈ U F (r + 1) (by omega) := Iff.rfl

theorem mem_K_iff_sub (g : Matrix.GeneralLinearGroup (Fin 3) F) :
    g ∈ K F r hr A hA ↔ ∃ x : Plane (ResidueField F),
      InIwahoriPower F (r + 1) (g.val - 1 - A * diag F x.val) := by
  simp only [mem_K, rep_inv_mul_mem_iff]

theorem K_le_U : K F r hr A hA ≤ U F r hr := by
  rintro g ⟨x, hx⟩
  exact mem_of_digit F r hr A hA hx

theorem U_le_K : U F (r + 1) (by omega) ≤ K F r hr A hA := by
  intro g hg
  apply (mem_K_iff_sub F r hr A hA g).mpr
  refine ⟨⟨0, by simp⟩, ?_⟩
  simpa only [diag_zero, mul_zero, sub_zero] using (mem_U F _ _ g).mp hg

theorem rep_mem_K (x : Plane (ResidueField F)) :
    rep F r hr A hA x.val ∈ K F r hr A hA :=
  ⟨x, by simp⟩

/-- With a multiplier of exact depth, the plane condition can be read
directly on any of the standard coset representatives. -/
theorem rep_mem_K_iff {B : Matrix (Fin 3) (Fin 3) F} (hB : InIwahoriPower F (-r) B)
    (hAB : A * B = 1) (hBA : B * A = 1) (x : Fin 3 → ResidueField F) :
    rep F r hr A hA x ∈ K F r hr A hA ↔ ∑ i, x i = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    have he := (rep_inv_mul_rep_mem_iff F r hr A hA hB hAB hBA y.val x).mp hy
    rw [← he]
    exact y.property
  · intro hx
    exact rep_mem_K F r hr A hA ⟨x, hx⟩

end Plane

/-- A scalar triple belongs to the plane in residue characteristic three. -/
def scalarDigit (hchar : residueCharacteristic F = 3) (a : ResidueField F) :
    Plane (ResidueField F) :=
  ⟨fun _ => a, by
    have h3 : (3 : ResidueField F) = 0 := by
      rw [← Nat.cast_three, ringChar.spec]
      change residueCharacteristic F ∣ 3
      rw [hchar]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_three, h3, zero_mul]⟩

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

theorem pow_mem (h : ℕ) :
    InIwahoriPower F (h : ℤ) (emb F E hdeg hres pi hpi ((pi : E) ^ h)) := by
  rw [emb_mem_iff, mem_lattice, ord_pow, ord_uniformizer E hpi]
  simp

/-- A field element in the positive layer has a scalar digit, hence
belongs to the plane subgroup. -/
theorem emb_mem_K (hchar : residueCharacteristic F = 3) (h : ℕ) (hh : 0 < h)
    (g : Matrix.GeneralLinearGroup (Fin 3) F) (t : E)
    (hg : g ∈ U F (h : ℤ) (by omega)) (ht : g.val = emb F E hdeg hres pi hpi t) :
    g ∈ K F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
      (pow_mem F E hdeg hres pi hpi h) := by
  have hdiff : t - 1 ∈ lattice E (h : ℤ) := by
    rw [← emb_mem_iff F E hdeg hres pi hpi, map_sub, map_one, ← ht]
    exact hg
  have hpow : ord E ((pi : E) ^ h) = ((h : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer E hpi]
    simp
  have hne : (pi : E) ^ h ≠ 0 := (ord_ne_top_iff E).mp (by rw [hpow]; simp)
  have hu : (t - 1) / (pi : E) ^ h ∈ lattice E 0 := by
    rw [div_mem_lattice_iff E _ _ (h : ℤ) 0 hpow, add_zero]
    exact hdiff
  let u : ringOfIntegers E := ⟨_, (mem_lattice_zero_iff E).mp hu⟩
  let a := (commonResidue F E hdeg hres).symm (residueMap E u)
  let x := scalarDigit F hchar a
  have hscalar : InIwahoriPower F 1 (emb F E hdeg hres pi hpi (u : E) - diag F x.val) := by
    have he := IwahoriGradedTrace.emb_sub_scalar F E hdeg hres pi hpi u
    change InIwahoriPower F 1 (emb F E hdeg hres pi hpi (u : E) -
      algebraMap F (Matrix (Fin 3) (Fin 3) F) (teichmuller F a : F)) at he
    rw [Matrix.algebraMap_eq_diagonal] at he
    exact he
  have hm := IwahoriTraceDual.mul_mem F (pow_mem F E hdeg hres pi hpi h) hscalar
  have hmul : (pi : E) ^ h * (u : E) = t - 1 := mul_div_cancel₀ _ hne
  rw [mul_sub, ← map_mul, hmul, map_sub, map_one, ← ht] at hm
  rw [mem_K_iff_sub]
  exact ⟨x, hm⟩

/-- If every element of the inducing subgroup is a field element times
a plane element, its intersection with the depth-`h` group lies in the
plane subgroup. The reverse inclusion only needs containment of the plane
in the inducing subgroup. -/
theorem intersection_mem_K (hchar : residueCharacteristic F = 3) (h : ℕ) (hh : 0 < h)
    (I : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F))
    (hI : ∀ g ∈ I, ∃ (t : Eˣ) (k : Matrix.GeneralLinearGroup (Fin 3) F),
      k ∈ K F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
        (pow_mem F E hdeg hres pi hpi h) ∧
      g.val = emb F E hdeg hres pi hpi (t : E) * k.val)
    (g : Matrix.GeneralLinearGroup (Fin 3) F) (hgI : g ∈ I)
    (hgU : g ∈ U F (h : ℤ) (by omega)) :
    g ∈ K F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
      (pow_mem F E hdeg hres pi hpi h) := by
  obtain ⟨t, k, hk, he⟩ := hI g hgI
  have hkU := K_le_U F _ _ _ _ hk
  have hq := (U F (h : ℤ) (by omega)).mul_mem hgU ((U F _ _).inv_mem hkU)
  have ht : (g * k⁻¹).val = emb F E hdeg hres pi hpi (t : E) := by
    rw [Units.val_mul, he, mul_assoc, Units.mul_inv, mul_one]
  have hqK := emb_mem_K F E hdeg hres pi hpi hchar h hh _ _ hq ht
  simpa only [inv_mul_cancel_right] using (K F _ _ _ _).mul_mem hqK hk

/-- The precise subgroup intersection for an inducing subgroup containing
the plane and admitting the given product decomposition. -/
theorem intersection_eq_K (hchar : residueCharacteristic F = 3) (h : ℕ) (hh : 0 < h)
    (I : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F))
    (hI : ∀ g ∈ I, ∃ (t : Eˣ) (k : Matrix.GeneralLinearGroup (Fin 3) F),
      k ∈ K F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
        (pow_mem F E hdeg hres pi hpi h) ∧
      g.val = emb F E hdeg hres pi hpi (t : E) * k.val)
    (hK : K F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
      (pow_mem F E hdeg hres pi hpi h) ≤ I) :
    I ⊓ U F (h : ℤ) (by omega) =
      K F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
        (pow_mem F E hdeg hres pi hpi h) := by
  exact le_antisymm (fun g hg =>
    intersection_mem_K F E hdeg hres pi hpi hchar h hh I hI g hg.1 hg.2)
    (le_inf hK (K_le_U F _ _ _ _))

end GL3LLC.IwahoriPlane
