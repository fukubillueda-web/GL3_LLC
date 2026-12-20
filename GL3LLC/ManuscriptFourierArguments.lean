import GL3LLC.ManuscriptAudit

/-!
# Alternate arguments for the Fourier comparison

These proofs follow the manuscript in §§9 and 11. The hypotheses use
the same Laurent coordinates, geometric reciprocity and Fourier signs
as the original formalization. A vector indexed by n has length n+1.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.ManuscriptFourier
open Fourier WittPolar
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

section Polar
open HahnSeries

/-- Successive subtraction of the worst Laurent pole. A pole of order
3d is replaced by a pole of order d by subtracting b³−b. -/
private theorem remove_poles (N : ℕ) (x : k⸨X⸩)
    (hx : ∀ j : ℤ, j < -(N:ℤ) → x.coeff j = 0) :
    ∃ p z b : k⸨X⸩, Polar p ∧ 0 ≤ z.order ∧ x = p + z + (b^3 - b) := by
  induction N generalizing x with
  | zero =>
    refine ⟨0,x,0,by simp [Polar],?_,by simp⟩
    by_contra! h
    have hz := coeff_order_eq_zero.mp (hx _ (by simpa using h))
    simp [hz] at h
  | succ N ih =>
    let d : ℤ := -((N+1:ℕ):ℤ)
    let c := x.coeff d
    have hd : d < 0 := by unfold d; omega
    have hy (j : ℤ) (hj : j < -(N:ℤ)) : (x-single d c).coeff j = 0 := by
      rw [coeff_sub,coeff_single]
      split
      · subst j; exact sub_self _
      rw [hx j (by unfold d at *; omega),sub_zero]
    by_cases h : (3:ℤ) ∣ d
    · obtain ⟨a,ha⟩ := h
      obtain ⟨u,hu⟩ := Finite.surjective_of_injective (frobenius k 3).injective c
      change u^3 = c at hu
      let t := single a u
      have ht : t^3 = single d c := by
        rw [show t = single a u from rfl,single_pow,hu,nsmul_eq_mul,ha]
        norm_num
      obtain ⟨p,z,b,hp,hz,he⟩ := ih (x-single d c+t) (by
        intro j hj
        have hj' : a ≠ j := by unfold d at ha; omega
        rw [coeff_add,hy j hj,show t = single a u from rfl,coeff_single,if_neg hj'.symm,zero_add])
      refine ⟨p,z,b+t,hp,hz,?_⟩
      rw [add_pow_char,ht]
      linear_combination he
    obtain ⟨p,z,b,hp,hz,he⟩ := ih _ hy
    refine ⟨p+single d c,z,b,?_,hz,by linear_combination he⟩
    intro j hj
    by_cases hdj : d = j
    · exact hdj ▸ And.intro hd h
    rw [coeff_add,coeff_single,if_neg (Ne.symm hdj),add_zero] at hj
    exact hp j hj

private theorem reduce_scalar (x : k⸨X⸩) :
    ∃ p z b : k⸨X⸩, Polar p ∧ 0 ≤ z.order ∧ x = p + z + (b^3 - b) :=
  remove_poles (-x.order).toNat x fun _ hj => coeff_eq_zero_of_lt_order (by omega)

variable {n : ℕ}

private def pad (a : WittPolar.Vector k n) : WittPolar.Vector k (n+1) :=
  TruncatedWittVector.mk 3 fun i => if h : i.val < n+1 then a.coeff ⟨i.val,h⟩ else 0

omit [Finite k] [CharP k 3] in
private theorem pad_last (a : WittPolar.Vector k n) : (pad a).coeff (Fin.last (n+1)) = 0 :=
  dif_neg (Nat.lt_irrefl _)

omit [Finite k] [CharP k 3] in
private theorem cut_pad (a : WittPolar.Vector k n) :
    TruncatedWittVector.truncate (Nat.le_succ (n+1)) (pad a) = a := by
  ext1 i
  rw [TruncatedWittVector.coeff_truncate]
  exact dif_pos i.isLt

private theorem add_reduced_last (a p z b : WittPolar.Vector k n) (x : k⸨X⸩)
    (hp : Standard p) (ht : p.coeff (Fin.last n) = 0)
    (hz : ∀ i, 0 ≤ (z.coeff i).order) (hu : z.coeff (Fin.last n) = 0)
    (ha : a = p + z + (mapW _ (frobenius k⸨X⸩ 3) b - b) + last n x) :
    ∃ P Z B : WittPolar.Vector k n, Standard P ∧ (∀ i, 0 ≤ (Z.coeff i).order) ∧
      a = P + Z + (mapW _ (frobenius k⸨X⸩ 3) B - B) := by
  obtain ⟨f,y,t,hf,hy,he⟩ := reduce_scalar x
  refine ⟨p + last n f,z + last n y,b + last n t,?_,?_,?_⟩
  · intro i
    by_cases hi : i = Fin.last n
    · rwa [hi,add_last_coeff_last,ht,zero_add]
    rw [add_last_coeff_of_ne _ _ _ hi]
    exact hp i
  · intro i
    by_cases hi : i = Fin.last n
    · rwa [hi,add_last_coeff_last,hu,zero_add]
    rw [add_last_coeff_of_ne _ _ _ hi]
    exact hz i
  have hF : mapW (n+1) (frobenius k⸨X⸩ 3) (last n t) = last n (t^3) := by
    ext1 i
    rw [mapW_coeff,last_coeff,last_coeff]
    split
    · rfl
    exact map_zero _
  rw [ha,he,last_add,last_add,last_sub,map_add,hF]
  abel

/-- Coordinate reduction in the Witt group. The induction carries
the integral and coboundary terms separately, so carries from the
lower coordinates are included in the final scalar correction. -/
theorem reduce_vector (a : WittPolar.Vector k n) :
    ∃ p z b : WittPolar.Vector k n, Standard p ∧ (∀ i, 0 ≤ (z.coeff i).order) ∧
      a = p + z + (mapW _ (frobenius k⸨X⸩ 3) b - b) := by
  induction n with
  | zero =>
    refine add_reduced_last a 0 0 0 (a.coeff (Fin.last 0)) (by simp [Standard,Polar])
      (by simp) (by simp) (by simp) ?_
    simp only [zero_add,map_zero,sub_zero]
    ext1 i
    rw [show i = Fin.last 0 by ext; simp,last_coeff_last]
  | succ n ih =>
    let cut := TruncatedWittVector.truncate (p := 3) (R := k⸨X⸩) (Nat.le_succ (n+1))
    obtain ⟨p,z,b,hp,hz,he⟩ := ih (cut a)
    let rest := a - (pad p + pad z + (mapW _ (frobenius k⸨X⸩ 3) (pad b) - pad b))
    have hc : cut rest = 0 := by
      unfold rest cut
      rw [map_sub,map_add,map_add,map_sub,← mapW_truncate,cut_pad,cut_pad,cut_pad,
        show TruncatedWittVector.truncate _ a = _ from he,sub_self]
    have hr : rest = last (n+1) (rest.coeff (Fin.last (n+1))) := by
      ext1 i
      by_cases h : i = Fin.last (n+1)
      · rw [h,last_coeff_last]
      rw [last_coeff_of_ne _ _ _ h]
      have hi : i.val < n+1 := by
        have := Fin.val_ne_of_ne h
        rw [Fin.val_last] at this
        omega
      have hx := congrArg (fun w : WittPolar.Vector k n => w.coeff ⟨i.val,hi⟩) hc
      simp only [cut,TruncatedWittVector.coeff_truncate,TruncatedWittVector.coeff_zero] at hx
      exact hx
    refine add_reduced_last a (pad p) (pad z) (pad b) _ ?_ (pad_last _) ?_ (pad_last _)
      (sub_eq_iff_eq_add'.mp hr)
    · intro i
      change Polar (if h : i.val < n+1 then p.coeff ⟨i.val,h⟩ else 0)
      split
      · exact hp _
      simp [Polar]
    intro i
    change 0 ≤ (if h : i.val < n+1 then z.coeff ⟨i.val,h⟩ else 0).order
    split
    · exact hz _
    simp

end Polar

section ExactSequence
open HahnSeries Filter Topology

omit [Finite k] [CharP k 3] in
private theorem leading_ne (x : k⸨X⸩ˣ) : (x:k⸨X⸩).leadingCoeff ≠ 0 :=
  leadingCoeff_eq_zero.not.mpr x.ne_zero

/-- The first Laurent monomial. -/
private def monomial : k⸨X⸩ˣ →* k⸨X⸩ˣ where
  toFun x := Units.mk0 (single (x:k⸨X⸩).order (x:k⸨X⸩).leadingCoeff)
    (single_ne_zero (leading_ne x))
  map_one' := by
    apply Units.ext
    simp only [Units.val_mk0,Units.val_one,order_one,leadingCoeff_one,single_zero_one]
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_mk0,Units.val_mul,order_mul x.ne_zero y.ne_zero,
      leadingCoeff_mul,single_mul_single]

omit [CharP k 3] in
private theorem quotient_principal (x : k⸨X⸩ˣ) : x / monomial x ∈ unitFiltration k⸨X⸩ 1 := by
  have ho : ord k⸨X⸩ (monomial x : k⸨X⸩) = ↑(x:k⸨X⸩).order := by
    rw [ord_laurent (monomial x).ne_zero]
    exact congrArg _ (order_single (a := (x:k⸨X⸩).order) (leading_ne x))
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice,Units.val_div_eq_div_val,
    div_sub_one (monomial x).ne_zero,div_mem_lattice_iff _ _ _ _ _ ho,laurent_mem_lattice_iff]
  intro i hi
  change ((x:k⸨X⸩) - single (x:k⸨X⸩).order (x:k⸨X⸩).leadingCoeff).coeff i = 0
  rw [coeff_sub,coeff_single,leadingCoeff_eq]
  split
  · subst i; exact sub_self _
  rw [coeff_eq_zero_of_lt_order (by omega),sub_zero]

omit [CharP k 3] in
private theorem monomial_principal (x : k⸨X⸩ˣ) (hx : x ∈ unitFiltration k⸨X⸩ 1) :
    monomial x = 1 := by
  have ho := (mem_unitGroup_iff_ord_eq_zero _ _).mp (unitFiltration_le_unitGroup _ _ hx)
  rw [ord_laurent x.ne_zero,← WithTop.coe_zero,WithTop.coe_eq_coe] at ho
  have h₀ := coeff_zero_of_mem_lattice k
    ((mem_unitFiltration_succ_iff_sub_mem_lattice _ 0 _).mp hx) (i := 0) (by decide)
  rw [coeff_sub,sub_eq_zero] at h₀
  apply Units.ext
  change single (x:k⸨X⸩).order (x:k⸨X⸩).leadingCoeff = 1
  rw [leadingCoeff_eq,ho,h₀]
  simp

omit [Finite k] [CharP k 3] in
private theorem monomial_single (i : ℤ) (c : kˣ) (x : k⸨X⸩ˣ) (hx : (x:k⸨X⸩) = single i (c:k)) :
    monomial x = x := by
  apply Units.ext
  change single (x:k⸨X⸩).order (x:k⸨X⸩).leadingCoeff = (x:k⸨X⸩)
  rw [hx,leadingCoeff_eq,order_single c.ne_zero,coeff_single_same]

/-- Extend the principal-unit character trivially over the parameter
and constants. The uniform exponent is sufficient for Witt length
Swan+1. -/
theorem wild_extension (χ : ContinuousQuasiChar k⸨X⸩) :
    ∃ η : ContinuousQuasiChar k⸨X⸩,
      (∀ x ∈ unitFiltration k⸨X⸩ 1, η x = χ x) ∧
      η (parameterUnit k) = 1 ∧ (∀ c, η (constantUnit k c) = 1) ∧
      η ^ (3 ^ (sw χ+1) : ℕ) = 1 := by
  let η := χ.toMonoidHom.comp (MonoidHom.id _ / monomial)
  have hη (x : k⸨X⸩ˣ) : η x = χ (x / monomial x) := rfl
  have hr (x : k⸨X⸩ˣ) (hx : x ∈ unitFiltration k⸨X⸩ 1) : η x = χ x := by
    rw [hη,monomial_principal x hx,div_one]
  have hc : Continuous η := by
    apply continuous_of_continuousAt_one
    exact χ.continuous.continuousAt.congr ((unitFiltration_isOpen k⸨X⸩ 1).eventually_mem
      ((unitFiltration k⸨X⸩ 1).one_mem) |>.mono (fun x hx => (hr x hx).symm))
  refine ⟨⟨η,hc⟩,hr,?_,?_,?_⟩
  · change η _ = _
    rw [hη,monomial_single 1 1 _ (parameterUnit_val k),div_self',map_one]
  · intro c
    change η _ = _
    rw [hη,monomial_single 0 c _ (constantUnit_coe c),div_self',map_one]
  apply ContinuousMonoidHom.ext
  intro x
  have hp (n : ℕ) : (x / monomial x) ^ (3^n : ℕ) ∈ unitFiltration k⸨X⸩ (n+1) := by
    induction n with
    | zero => simpa using quotient_principal x
    | succ n ih =>
      rw [pow_succ,pow_mul]
      have h := principal_layer_pow k⸨X⸩ _ (by omega) _ ih
      rwa [show residueCharacteristic k⸨X⸩ = 3 from ringChar.eq _ 3] at h
  rw [ContinuousMonoidHom.pow_apply]
  change (η x) ^ _ = 1
  rw [hη,← map_pow]
  exact (sw_le_iff_trivial χ (sw χ)).mp le_rfl _
    (unitFiltration_antitone _ (Nat.le_succ _) (hp _))

/-- Abbes–Saito, Compositio 146 (2010), §2.5 (2.5.1)–(2.5.2),
pp. 1512–13, https://arxiv.org/pdf/0809.0180#page=6. Surjectivity of
the connecting map, via local reciprocity and the same cyclic character
as in WittPolar.artinSchreierWitt. There is no condition on poles or
conductor in this input. -/
axiom Classical.asw_surjective (n : ℕ) (χ : ContinuousQuasiChar k⸨X⸩)
    (h : χ ^ (3 ^ (n+1) : ℕ) = 1) : ∃ a : WittPolar.Vector k n, IsCharacter a χ

end ExactSequence

section Quadratic
open HahnSeries CubicResidueData ResidualCharThree
variable {n : ℕ}

private theorem half {d : ℤ} {x : k⸨X⸩} (hx : x ∈ lattice k⸨X⸩ d) :
    x / 2 ∈ lattice k⸨X⸩ d := by
  have h : residueCharacteristic k⸨X⸩ = 3 := ringChar.eq _ 3
  have he : ord k⸨X⸩ (2:k⸨X⸩) = 0 := by
    simpa using ord_natCast_eq_zero_of_lt_residueCharacteristic k⸨X⸩
      (show 0 < 2 by decide) (by omega)
  rwa [div_mem_lattice_iff _ _ _ 0 d he,zero_add]

/-- Compare e₂(x−x²/2) with 1+x by their quotient at depth 3r.
For use in the conductor bound we state the two depth inequalities
separately. -/
private theorem via_exp (a : WittPolar.Vector k n) (N : ℕ) (ha : Fil N a)
    (χ : ContinuousQuasiChar k⸨X⸩) (h : Represents a χ) (r : ℕ) (hr : N < 3*r)
    (hc : sw χ < 3*r) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (r:ℤ))
    (u : k⸨X⸩ˣ) (hu : (u:k⸨X⸩) = 1+x) :
    χ u = (laurentPsi k).character (-(single 1 1 * D a * (x-x^2/2))) := by
  let y := x-x^2/2
  have h2 : x^2/2 ∈ lattice k⸨X⸩ (r+(r:ℤ)) := half (by rw [sq]; exact mul_mem_lattice _ hx hx)
  have hy : y ∈ lattice k⸨X⸩ (r:ℤ) :=
    sub_mem_lattice _ hx (lattice_antitone _ (by omega) h2)
  have he : y+y^2/2 ∈ lattice k⸨X⸩ (r:ℤ) := by
    rw [sq]
    exact add_mem_lattice _ hy (lattice_antitone _ (by omega) (half (mul_mem_lattice _ hy hy)))
  let v := positiveUnitOfLattice k⸨X⸩ (show 0 < r by omega) ⟨_,he⟩
  have hv : (v.val:k⸨X⸩) = 1+y+y^2/2 := by
    rw [coe_positiveUnitOfLattice,add_assoc]
  have hδ : (v.val:k⸨X⸩) - u ∈ lattice k⸨X⸩ (3*(r:ℤ)) := by
    have hd : y-x ∈ lattice k⸨X⸩ (r+(r:ℤ)) := by
      rw [show y-x = -(x^2/2) by unfold y; ring]
      exact neg_mem_lattice _ h2
    rw [hv,hu,show 1+y+y^2/2 - (1+x) = (y-x)*(y+x)/2 by unfold y; ring,
      show 3*(r:ℤ) = r+r+(r:ℤ) by ring]
    exact half (mul_mem_lattice _ hd (add_mem_lattice _ hy hx))
  have hu0 : ord k⸨X⸩ (u:k⸨X⸩) = 0 := by
    apply (mem_unitGroup_iff_ord_eq_zero _ _).mp
    apply unitFiltration_le_unitGroup _ 1
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice,hu,add_sub_cancel_left]
    exact lattice_antitone _ (by omega) hx
  have hq : v.val / u ∈ unitFiltration k⸨X⸩ (3*r) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show 3*r ≠ 0 by omega)
    rw [ht,mem_unitFiltration_succ_iff_sub_mem_lattice,Units.val_div_eq_div_val,
      div_sub_one u.ne_zero,div_mem_lattice_iff _ _ _ 0 _ hu0,zero_add,← Nat.succ_eq_add_one,← ht]
    exact_mod_cast hδ
  have hvu := (sw_le_iff_trivial χ _).mp le_rfl _
    (unitFiltration_antitone _ hc hq)
  rw [map_div,div_eq_one] at hvu
  rw [← hvu,(represents_iff _ _).mp h _ (unitFiltration_antitone _ (by omega) v.property)]
  exact character_exp2 a N ha r hr y hy _ hv

/-- A top layer deeper than the given Witt filtration would be trivial
by the ghost formula. This supplies the needed filtration bound. -/
theorem sw_bound (a : WittPolar.Vector k n) (N : ℕ) (ha : Fil N a)
    (χ : ContinuousQuasiChar k⸨X⸩) (h : Represents a χ) : sw χ ≤ N := by
  by_contra! hgt
  have he : sw χ ≤ sw χ - 1 := by
    apply (sw_le_iff_trivial _ _).mpr
    rw [Nat.sub_add_cancel (by omega : 1 ≤ sw χ)]
    intro u hu
    have hx := StationaryQuadraticConductor.unit_displacement_mem k⸨X⸩
      (show 0 < sw χ by omega) hu
    rw [via_exp a N ha χ h (sw χ) (by omega) (by omega) _ hx _
      (show (u:k⸨X⸩) = 1 + ((u:k⸨X⸩)-1) by ring)]
    have hy : (u:k⸨X⸩)-1-((u:k⸨X⸩)-1)^2/2 ∈ lattice k⸨X⸩ (sw χ:ℤ) := by
      rw [sq]
      exact sub_mem_lattice _ hx (lattice_antitone _ (by omega) (half (mul_mem_lattice _ hx hx)))
    exact ((laurentPsi k).trivialOnLattice_iff _).mpr (by rw [laurentPsi_conductor]; omega) _
      (neg_mem_lattice _ (mul_mem_lattice _ (log_derivative_mem a N ha) hy))
  omega

theorem quadratic_unit (a : WittPolar.Vector k n) (N : ℕ) (ha : Fil N a)
    (χ : ContinuousQuasiChar k⸨X⸩) (h : Represents a χ)
    (r : ℕ) (hr : N < 3*r) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (r:ℤ))
    (u : k⸨X⸩ˣ) (hu : (u:k⸨X⸩) = 1+x) :
    (χ u : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (absoluteTraceThree k (LaurentSupport.residue (-D a * (x-x^2/2)))).val / 3) := by
  rw [via_exp a N ha χ h r hr ((sw_bound a N ha χ h).trans_lt hr) x hx u hu,laurentPsi_exp,
    mul_assoc (single (1:ℤ) (1:k)),← mul_neg,← neg_mul,coeff_single_mul,one_mul,zero_sub]
  rfl

/-- Refined Swan detection in polar coordinates. The degree −N−1
coefficient of D is visible on the last principal-unit layer. -/
theorem weight_eq (a : WittPolar.Vector k n) (ha : Standard a)
    (χ : ContinuousQuasiChar k⸨X⸩) (h : Represents a χ) : weight a = sw χ := by
  let N := weight a
  have hf := (fil_iff_weight_le N a).mpr le_rfl
  apply le_antisymm _ (sw_bound a N hf χ h)
  by_contra! hs
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hs
  have hD := ord_D a N ha rfl hN
  have hnD := (ord_ne_top_iff _).mp (by rw [hD]; simp : ord k⸨X⸩ (D a) ≠ ⊤)
  rw [ord_laurent hnD,WithTop.coe_eq_coe] at hD
  have hn : (D a).coeff (-(N:ℤ)-1) ≠ 0 := by
    rw [← hD]
    exact mt coeff_order_eq_zero.mp hnD
  letI := ZMod.algebra k 3
  obtain ⟨b,hb⟩ := Algebra.trace_surjective (ZMod 3) k 1
  let c := -b / (D a).coeff (-(N:ℤ)-1)
  let x : k⸨X⸩ := single (N:ℤ) c
  have hx : x ∈ lattice k⸨X⸩ (N:ℤ) := laurent_single_mem k N c
  have hy : x+x^2/2 ∈ lattice k⸨X⸩ (N:ℤ) := by
    rw [sq]
    exact add_mem_lattice _ hx (lattice_antitone _ (by omega) (half (mul_mem_lattice _ hx hx)))
  let v := positiveUnitOfLattice k⸨X⸩ hN ⟨_,hy⟩
  have hv : (v.val:k⸨X⸩) = 1+x+x^2/2 := by rw [coe_positiveUnitOfLattice,add_assoc]
  have ht := (sw_le_iff_trivial χ _).mp le_rfl _ (unitFiltration_antitone _ hs v.property)
  rw [(represents_iff _ _).mp h _ (unitFiltration_antitone _ hN v.property),
    character_exp2 a N hf N (by omega) x hx _ hv,laurentPsi_units,coeff_neg,
    coeff_mul_single,coeff_single_mul,zero_sub,one_mul,
    show (D a).coeff (-(N:ℤ)-1) * c = -b from mul_div_cancel₀ _ hn,neg_neg] at ht
  have hh : ZMod.stdAddChar (Algebra.trace (ZMod 3) k b) = 1 := congrArg Units.val ht
  rw [hb,← (ZMod.stdAddChar (N := 3)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff] at hh
  exact one_ne_zero hh

/-- Lemma 9.1 via the connecting map, pole reduction and the unit formula.
Integral Witt classes are absorbed in the tame quotient. -/
theorem polar_decomposition (χ : ContinuousQuasiChar k⸨X⸩) :
    ∃ (a : WittPolar.Vector k (sw χ)) (τ : ContinuousQuasiChar k⸨X⸩),
      Standard a ∧ Fil (sw χ) a ∧ weight a = sw χ ∧
      QuasiCharTrivialOnUnitFiltration _ τ 1 ∧ χ = τ * character a ∧
      (0 < sw χ → ord k⸨X⸩ (D a) = ↑(-((sw χ):ℤ)-1)) := by
  obtain ⟨η,hη,_,_,he⟩ := wild_extension χ
  obtain ⟨a,hw⟩ := Classical.asw_surjective _ η he
  obtain ⟨p,z,b,hp,hz,ha⟩ := reduce_vector a
  have hf : Fil 0 z := by
    intro i
    simp only [Nat.cast_zero,neg_zero]
    exact mul_nonneg (by positivity) (hz i)
  have ht := (sw_le_iff_trivial _ 0).mp
    (sw_bound z 0 hf (character z) (by rw [represents_iff]; simp))
  have hr : Represents p χ := by
    apply (represents_iff _ _).mpr
    intro u hu
    rw [← hη u hu,hw.unique,ha,character_add_coboundary,character_add,
      ContinuousMonoidHom.mul_apply,ht u hu,mul_one]
  have hwt := weight_eq p hp χ hr
  refine ⟨p,χ * (character p)⁻¹,hp,(fil_iff_weight_le _ _).mpr hwt.le,hwt,hr,?_,
    fun hpos => ord_D p _ hp hwt.symm hpos⟩
  apply ContinuousMonoidHom.ext
  intro x
  change χ x = χ x * (character p x)⁻¹ * character p x
  rw [inv_mul_cancel_right]

end Quadratic

section Tame
open LocalWeil MonomialInduction CubicNormalOverfield ArtinTraceCharacter
open scoped Classical LocalWeil CubicNormalOverfield
open private smooth_transport from GL3LLC.FourierFormalTransport
open private order_of_nonzero_residue from GL3LLC.StrictBetaNormalization

section Uniformizer
variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- Prime-to-p roots of unity distinct from 1 remain distinct from 1
on reduction. -/
private theorem root_unit (n : ℕ) (hn : ¬ residueCharacteristic E ∣ n)
    (z : E) (hz : ord E z = 0) (hp : z ^ n = 1) (hne : z ≠ 1) :
    ord E (z-1) = 0 := by
  let a : ringOfIntegers E := ⟨z,(ord_nonneg_iff_mem_integer E _).mp hz.ge⟩
  have ha : a^n = 1 := by
    apply Subtype.ext
    rw [Subring.coe_pow,Subring.coe_one]
    exact hp
  have he : residueMap E a ≠ 1 := by
    intro h
    have hn' : (n : ResidueField E) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (ResidueField E) (ringChar (ResidueField E))]
      exact hn
    have hs : (∑ i ∈ Finset.range n, a ^ i) ≠ 0 := by
      intro h₀
      exact hn' (by simpa [map_sum,h] using congrArg (residueMap E) h₀)
    have hprod := geom_sum_mul a n
    rw [ha,sub_self] at hprod
    exact hne (congrArg Subtype.val (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hs)))
  exact order_of_nonzero_residue E (a-1)
    (by rw [map_sub,map_one,sub_ne_zero]; exact he)

open Polynomial in
private theorem principal_nth (n : ℕ) (hn : ¬ residueCharacteristic E ∣ n)
    (t : ringOfIntegers E) (ht : residueMap E t = 1) :
    ∃ v : E, ord E v = 0 ∧ v ^ n = (t:E) := by
  haveI : HenselianRing (ringOfIntegers E) (IsLocalRing.maximalIdeal (ringOfIntegers E)) := by
    letI := IsTopologicalAddGroup.rightUniformSpace E
    letI := isUniformAddGroup_of_addCommGroup (G := E)
    infer_instance
  have hn' : (n : ResidueField E) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ResidueField E) (ringChar (ResidueField E))]
    exact hn
  let f : (ringOfIntegers E)[X] := X ^ n - C t
  have hval : f.eval 1 ∈ IsLocalRing.maximalIdeal (ringOfIntegers E) := by
    rw [← mem_lattice_one_iff_mem_maximalIdeal, ← residueMap_eq_zero_iff]
    simp [f,ht]
  have hderiv : IsUnit (residueMap E (f.derivative.eval 1)) := by
    rw [isUnit_iff_ne_zero]
    simpa [f,derivative_X_pow] using hn'
  obtain ⟨v,hv,hv'⟩ := HenselianRing.is_henselian f
    (monic_X_pow_sub_C t (show n ≠ 0 from fun h => hn (h.symm ▸ dvd_zero _))) 1 hval hderiv
  have he : v ^ n = t := by simpa [IsRoot.def,f,sub_eq_zero] using hv
  have hr : residueMap E v = 1 := by
    have h := (residueMap_eq_zero_iff E _).mpr ((mem_lattice_one_iff_mem_maximalIdeal E _).mpr hv')
    rwa [map_sub,map_one,sub_eq_zero] at h
  exact ⟨v,order_of_nonzero_residue E v (by simp [hr]),by exact_mod_cast he⟩

end Uniformizer

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]

/-- Choose u with uʳ in the ground field. The unit in its rth power
comes from lifting the common residue. -/
theorem tame_uniformizer (hr : residueDegree F E = 1)
    (ht : ¬ residueCharacteristic F ∣ Module.finrank F E) :
    ∃ u : E, ord E u = 1 ∧ Algebra.adjoin F ({u} : Set E) = ⊤ ∧
      ∃ b : F, u ^ Module.finrank F E = algebraMap F E b := by
  let r := Module.finrank F E
  have hram := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hr,mul_one] at hram
  obtain ⟨π,hπ⟩ := exists_ord_eq E 1
  obtain ⟨b,hb⟩ := exists_ord_eq F 1
  have hπ0 : π ≠ 0 := (ord_ne_top_iff E).mp (by simp [hπ])
  let y := algebraMap F E b / π^r
  have hy : ord E y = 0 := by
    rw [show y = _ from rfl,ord_div,ord_pow,ord_algebraMap,hπ,hb,← hram]
    simp [r]
  let d : ringOfIntegers E := ⟨y,(ord_nonneg_iff_mem_integer E _).mp hy.ge⟩
  have hcard : Nat.card (ResidueField E) = Nat.card (ResidueField F) ^ residueDegree F E := by
    rw [residueDegree_eq_finrank_residueField]
    exact Module.natCard_eq_pow_finrank
  rw [hr,pow_one] at hcard
  letI := residueFieldFintype F
  letI := residueFieldFintype E
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hcard
  obtain ⟨c,hc⟩ := (Fintype.bijective_iff_injective_and_card (extensionResidueMap F E)).mpr
    ⟨(extensionResidueMap F E).injective,hcard.symm⟩ |>.2 (residueMap E d)
  let a := teichmuller F c
  let l := algebraMap (ringOfIntegers F) (ringOfIntegers E) a
  have hl : residueMap E l = residueMap E d := by
    rw [show residueMap E l = extensionResidueMap F E (residueMap F a) from
      (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
        (ValuativeRel.valuation F) (ValuativeRel.valuation E) a).symm,
      residueMap_teichmuller]
    exact hc
  have hl0 : ord E (l:E) = 0 := by
    apply order_of_nonzero_residue
    rw [hl]
    intro h
    have hm : y ∈ lattice E 1 := (residueMap_eq_zero_iff E d).mp h
    rw [mem_lattice,hy] at hm
    exact not_le_of_gt zero_lt_one hm
  have hl' := (ord_ne_top_iff E).mp (by simp [hl0] : ord E (l:E) ≠ ⊤)
  let t : ringOfIntegers E := ⟨y/(l:E),(ord_nonneg_iff_mem_integer E _).mp (by
    rw [ord_div,hy,hl0]; simp)⟩
  have ht' : residueMap E t = 1 := by
    rw [← map_one (residueMap E),residueMap_eq_residueMap_iff]
    change y / (l:E) - 1 ∈ lattice E 1
    rw [div_sub_one hl',div_mem_lattice_iff E _ _ _ _ hl0,zero_add]
    exact (residueMap_eq_residueMap_iff E d l).mp hl.symm
  obtain ⟨v,hv,hvr⟩ := principal_nth E r (by rw [residueCharacteristic_extension_eq F E]; exact ht) t ht'
  have hu : ord E (v*π) = 1 := by rw [ord_mul,hv,zero_add]; exact hπ
  let u : ringOfIntegers E := ⟨v*π,(ord_nonneg_iff_mem_integer E _).mp (by rw [hu]; simp)⟩
  refine ⟨v*π,hu,CubicDifferent.field_adjoin_eq_top_of_integer_adjoin_eq_top F E u
    (algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one F E hr u
      ((ord_eq_one_iff_isUniformizer E _).mp hu)),b / (a:F),?_⟩
  change (v*π)^r = _
  rw [mul_pow,hvr,map_div₀]
  change algebraMap F E b / π^r / (l:E) * π^r = algebraMap F E b / (l:E)
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero r hπ0)]

variable [Algebra.IsSeparable F E]

open BoundaryResidueAction CubicEmbeddingRepresentation in
/-- All conjugate uniformizers differ by tame roots. Thus the normal
closure adds only an unramified extension over E. It suffices to show
that the residual Galois action over E is faithful. -/
theorem tame_splitting (ht : ¬ residueCharacteristic F ∣ Module.finrank F E)
    (u : E) (hu : ord E u = 1) (hg : Algebra.adjoin F ({u} : Set E) = ⊤)
    (b : F) (hb : u ^ Module.finrank F E = algebraMap F E b) :
    ramificationIndex E (overfield F E) = 1 := by
  let L := overfield F E
  let r := Module.finrank F E
  letI : Algebra (ResidueField E) (ResidueField L) := (extensionResidueMap E L).toAlgebra
  have hfaith : Function.Injective (action E L) := by
    apply (injective_iff_map_eq_one _).mpr
    intro g h
    have hfix (y : E →ₐ[F] L) : g (y u) = y u := by
      let π := algebraMap E L u
      have hπ : π ≠ 0 := (map_ne_zero (algebraMap E L)).mpr ((ord_ne_top_iff E).mp (by simp [hu]))
      let z := y u / π
      have hz : z ^ r = 1 := by
        change (y u / algebraMap E L u) ^ Module.finrank F E = _
        rw [div_pow,← map_pow,← map_pow,hb,y.commutes,IsScalarTower.algebraMap_apply F E L,
          ← hb,map_pow,div_self (pow_ne_zero _ hπ)]
      have hz' : ord L z = 0 := by
        obtain ⟨s,rfl⟩ := exists_extension F E L y
        change ord L (s π / π) = _
        unfold π
        rw [ord_div,ord_galoisConjugate F L,ord_algebraMap,hu]
        simp
      have hzne := (ord_ne_top_iff L).mp (by simp [hz'] : ord L z ≠ ⊤)
      let a : ringOfIntegers L := ⟨z,(ord_nonneg_iff_mem_integer L _).mp hz'.ge⟩
      have he : residueMap L (galoisIntegerEquiv E L g a) = residueMap L a := by
        rw [← action_residue,h]; rfl
      have hmem : g z / z - 1 ∈ lattice L 1 := by
        rw [div_sub_one hzne,div_mem_lattice_iff L _ _ _ _ hz',zero_add]
        exact (residueMap_eq_residueMap_iff L _ _).mp he
      have heq : g z / z = 1 := by
        by_contra hne
        have h₀ := root_unit L r (by rw [residueCharacteristic_extension_eq F L]; exact ht)
          (g z / z) (by rw [ord_div,ord_galoisConjugate E L,hz'];simp)
          (by rw [div_pow,← map_pow,hz,map_one,div_one]) hne
        rw [mem_lattice,h₀] at hmem
        exact not_le_of_gt zero_lt_one hmem
      have hgz := (div_eq_one_iff_eq hzne).mp heq
      unfold z π at hgz
      rw [map_div₀,g.commutes] at hgz
      exact (div_left_inj' hπ).mp hgz
    let K : IntermediateField F L :=
      { carrier := {x | g x = x}
        zero_mem' := map_zero g
        one_mem' := map_one g
        add_mem' := fun {x y} hx hy => (map_add g x y).trans (congrArg₂ (·+·) hx hy)
        mul_mem' := fun {x y} hx hy => (map_mul g x y).trans (congrArg₂ (·*·) hx hy)
        algebraMap_mem' := fun x => (g.restrictScalars F).commutes x
        inv_mem' := fun x hx => (map_inv₀ g x).trans (congrArg Inv.inv hx) }
    have hall : IntermediateField.normalClosure F E L ≤ K := by
      apply normalClosure_le_iff.mpr
      intro y
      have he : (g.restrictScalars F).toAlgHom.comp y = y := by
        apply AlgHom.ext_of_adjoin_eq_top hg
        rintro _ rfl
        exact hfix y
      rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun he x
    rw [(Algebra.IsAlgebraic.isNormalClosure_iff.mp (inferInstance : IsNormalClosure F E L)).2] at hall
    exact AlgEquiv.ext fun x => hall (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField F L))
  have h := Nat.card_le_card_of_injective (action E L) hfaith
  rw [IsGalois.card_aut_eq_finrank,BoundaryTraceResidue.residue_card E L,
    finrank_eq_ramificationIndex_mul_residueDegree] at h
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right (by rwa [one_mul])
    (residueDegree_pos E L)) (ramificationIndex_pos E L)

/-- The leading norm is trace. Its surjectivity preserves the last
nontrivial unit layer even if the unramified degree is divisible by p. -/
theorem unramified_conductor (he : ramificationIndex F E = 1)
    (χ : ContinuousQuasiChar F) (m : ℕ) (hm : 0 < m)
    (hc : (canonicalLocalQuasiCharData F χ).conductor = m+1) :
    IsMultiplicativeConductor E χ.compNorm (m+1) := by
  let ν := canonicalLocalQuasiCharData F χ
  have htriv : QuasiCharTrivialOnUnitFiltration F χ (m+1) := hc ▸ ν.isConductor.trivial
  have hd (u : Eˣ) (hu : u ∈ unitFiltration E m) :
      (normUnits F E u : F) - 1 - trace F E ((u:E)-1) ∈ lattice F ((m+1:ℕ):ℤ) := by
    have hx := StationaryQuadraticConductor.unit_displacement_mem E hm hu
    have h := (TameHighNorm.norm_bounds F E 1 he m _ (lattice_antitone _ (by omega) hx)).2
    rw [add_sub_cancel] at h
    rw [coe_normUnits,norm_apply,trace_apply]
    exact h
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro u hu
    have hx := (mem_unitFiltration_succ_iff_sub_mem_lattice E m _).mp hu
    have ht := trace_mem_lattice F E he _ hx
    have h := hd u (unitFiltration_antitone _ (Nat.le_succ m) hu)
    change χ (normUnits F E u) = 1
    apply htriv
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice]
    simpa only [sub_add_cancel] using add_mem_lattice _ h ht
  intro hv
  have hlow : QuasiCharTrivialOnUnitFiltration F χ m := by
    intro u hu
    let x := (u:F)-1
    have hx : x ∈ lattice F (m:ℤ) := StationaryQuadraticConductor.unit_displacement_mem F hm hu
    obtain ⟨z,hz⟩ := integralTrace_surjective F E he 1
    have hz' : trace F E (z:E) = 1 := by rw [← coe_integralTrace,hz]; rfl
    let y := algebraMap F E x * (z:E)
    have hy : y ∈ lattice E (m:ℤ) := by
      have h : algebraMap F E x ∈ lattice E (m:ℤ) := by
        rwa [mem_lattice,ord_algebraMap,he,one_nsmul,← mem_lattice]
      unfold y
      simpa only [add_zero] using mul_mem_lattice _ h ((mem_lattice_zero_iff E).mpr z.property)
    let v := positiveUnitOfLattice E hm ⟨y,hy⟩
    have hvv : (v.val:E)-1 = y := by rw [coe_positiveUnitOfLattice,add_sub_cancel_left]
    have h := hd _ v.property
    rw [hvv, show trace F E y = x by
      rw [trace_apply,show y = x • (z:E) from (Algebra.smul_def _ _).symm,
        map_smul,← trace_apply,hz',smul_eq_mul,mul_one]] at h
    unfold x at h
    rw [sub_sub_sub_cancel_right] at h
    have hn : normUnits F E v.val ∈ unitGroup F := by
      rw [mem_unitGroup_iff_ord_eq_zero,coe_normUnits,ord_norm,
        (mem_unitGroup_iff_ord_eq_zero E _).mp (unitFiltration_le_unitGroup _ _ v.property),smul_zero]
    have hq := htriv _ ((div_mem_unitFiltration_iff_congruentAtDepth F _ _ _ hn
      (unitFiltration_le_unitGroup _ _ hu)).mpr ((congruentAtDepth_iff_sub_mem_lattice F _ _ _).mpr h))
    rw [map_div,div_eq_one] at hq
    exact hq.symm.trans (hv _ v.property)
  have h := ν.isConductor.minimal _ hlow
  change (canonicalLocalQuasiCharData F χ).conductor ≤ m at h
  omega

/-- After the unramified base change the two images of the uniformizer
differ by a nontrivial rth root. Its mth power is still nontrivial in
the residue field, so their mth powers differ at order exactly m. -/
private theorem power_difference (r m : ℕ) (ht : ¬ residueCharacteristic E ∣ r)
    (hcop : r.Coprime m) (a b : E) (ha : ord E a = 1) (hb : ord E b = 1)
    (hp : a^r = b^r) (hne : a ≠ b) :
    ord E (a^m-b^m) = ((m:ℤ):WithTop ℤ) := by
  have hb' := (ord_ne_top_iff E).mp (by simp [hb] : ord E b ≠ ⊤)
  let z := a / b
  have hz : z ^ r = 1 := by rw [div_pow,hp,div_self (pow_ne_zero _ hb')]
  have hz' : z ^ m ≠ 1 := by
    intro h
    have hdiv := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz) (orderOf_dvd_of_pow_eq_one h)
    rw [hcop.gcd_eq_one,Nat.dvd_one,orderOf_eq_one_iff] at hdiv
    exact hne ((div_eq_one_iff_eq hb').mp hdiv)
  have h := root_unit E r ht (z^m) (by
    rw [ord_pow,show ord E z = 0 by rw [ord_div,ha,hb];simp,smul_zero])
    (by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]) hz'
  have he : a^m-b^m = (z^m-1)*b^m := by
    rw [div_pow,sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hb'),one_mul]
  rw [he,ord_mul,h,zero_add,ord_pow,hb]
  simp

omit [Algebra.IsSeparable F E] in
set_option maxHeartbeats 650000 in
/-- On degree m the inertia action on displacements scales by ζᵐ,
hence on coefficients by ζ⁻ᵐ. Test the two characters on a preimage
under the difference of these scalings. -/
theorem separate_conjugates (r m : ℕ) (ht : ¬ residueCharacteristic E ∣ r)
    (hm : 0 < m) (hcop : r.Coprime m) (π : E) (hπ : ord E π = 1)
    (σ τ : Gal(E/F)) (hs : σ ∈ lowerSet F E 0) (htau : τ ∈ lowerSet F E 0)
    (hp : (σ π)^r = (τ π)^r) (hne : σ π ≠ τ π)
    (χ : ContinuousQuasiChar E) (hc : IsMultiplicativeConductor E χ (m+1)) :
    ∃ v ∈ unitFiltration E m,
      χ (Units.map σ.toAlgHom.toMonoidHom v) ≠ χ (Units.map τ.toAlgHom.toMonoidHom v) := by
  by_contra! hall
  have hlow : QuasiCharTrivialOnUnitFiltration E χ m := by
    intro u hu
    let d := (σ π)^m - (τ π)^m
    have hd : ord E d = ((m:ℤ):WithTop ℤ) :=
      power_difference E r m ht hcop _ _ ((ord_galoisConjugate F E _ _).trans hπ)
        ((ord_galoisConjugate F E _ _).trans hπ) hp hne
    have hd' := (ord_ne_top_iff E).mp (by simp [hd] : ord E d ≠ ⊤)
    have hu' := StationaryQuadraticConductor.unit_displacement_mem E hm hu
    let y : ringOfIntegers E := ⟨((u:E)-1)/d,(mem_lattice_zero_iff E).mp (by
      rw [div_mem_lattice_iff E _ _ _ _ hd,add_zero]; exact hu')⟩
    have hπm : π^m ∈ lattice E (m:ℤ) := by rw [mem_lattice,ord_pow,hπ];simp
    have hx : π^m * (y:E) ∈ lattice E (m:ℤ) := by
      simpa only [add_zero] using mul_mem_lattice _ hπm ((mem_lattice_zero_iff E).mpr y.property)
    let v := positiveUnitOfLattice E hm ⟨_,hx⟩
    let S := Units.map σ.toAlgHom.toMonoidHom v.val
    let T := Units.map τ.toAlgHom.toMonoidHom v.val
    have hS : (S:E) = 1+(σ π)^m * σ (y:E) := by
      change σ (v.val:E) = _
      rw [coe_positiveUnitOfLattice,map_add,map_one,map_mul,map_pow]
    have hT : (T:E) = 1+(τ π)^m * τ (y:E) := by
      change τ (v.val:E) = _
      rw [coe_positiveUnitOfLattice,map_add,map_one,map_mul,map_pow]
    have ht₀ : (T:E)-1 ∈ lattice E (m:ℤ) := by
      change τ (v.val:E)-1 ∈ _
      rw [coe_positiveUnitOfLattice,map_add,map_one,add_sub_cancel_left,
        mem_lattice,ord_galoisConjugate F E,← mem_lattice]
      exact hx
    have herr (g : Gal(E/F)) (hg : g ∈ lowerSet F E 0) :
        (g π)^m * (g (y:E)-(y:E)) ∈ lattice E ((m+1:ℕ):ℤ) := by
      have hg' : (g π)^m ∈ lattice E (m:ℤ) := by
        rw [← map_pow,mem_lattice,ord_galoisConjugate F E,← mem_lattice]
        exact hπm
      simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_add,zero_add] using mul_mem_lattice E hg' (hg y)
    have hsub : (S:E)-(T:E)-((u:E)-1) ∈ lattice E ((m+1:ℕ):ℤ) := by
      have hdt : d * (y:E) = (u:E)-1 := mul_div_cancel₀ _ hd'
      rw [hS,hT,← hdt]
      convert sub_mem_lattice E (herr σ hs) (herr τ htau) using 1
      unfold d
      ring
    have hcross : ((T:E)-1)*((u:E)-1) ∈ lattice E ((m+1:ℕ):ℤ) :=
      lattice_antitone E (by omega) (mul_mem_lattice E ht₀ hu')
    have he : (S:E) - (T*u:Eˣ).val ∈ lattice E ((m+1:ℕ):ℤ) := by
      rw [Units.val_mul]
      convert sub_mem_lattice E hsub hcross using 1
      ring
    have hg (g : Gal(E/F)) : Units.map g.toAlgHom.toMonoidHom v.val ∈ unitGroup E := by
      rw [mem_unitGroup_iff_ord_eq_zero]
      change ord E (g (v.val:E)) = 0
      rw [ord_galoisConjugate F E]
      exact (mem_unitGroup_iff_ord_eq_zero E _).mp (unitFiltration_le_unitGroup _ _ v.property)
    have heq := hc.trivial _ ((div_mem_unitFiltration_iff_congruentAtDepth E _ S (T*u)
      (hg σ) ((unitGroup E).mul_mem (hg τ) (unitFiltration_le_unitGroup _ _ hu))).mpr
      ((congruentAtDepth_iff_sub_mem_lattice E _ _ _).mpr he))
    have hv : χ S = χ T := hall _ v.property
    rw [map_div,div_eq_one,map_mul,hv] at heq
    exact (mul_left_cancel ((mul_one (χ T)).trans heq)).symm
  exact Nat.not_succ_le_self m (hc.minimal _ hlow)

/-- Inertia is transitive on the embeddings since the stabilizer
already realizes all degrees. -/
private theorem inertia_transporter (hr : residueDegree F E = 1) (y : Points F E) :
    ∃ s ∈ inertia F, s • base F E = y := by
  obtain ⟨g,hg⟩ := exists_transporter F E y
  obtain ⟨t,ht⟩ := exists_ord_eq E (Full.degree F g)
  obtain ⟨a,ha⟩ := (reciprocity E).1 (Units.mk0 t ((ord_ne_top_iff E).mp (by simp [ht])))
  have hd : Full.degree F (inclusion F E a) = Full.degree F g := by
    apply WithTop.coe_injective
    rw [Full.degree,← ord_coe_eq_unitOrder,recMap_inclusion,coe_normUnits,ord_norm,
      hr,one_nsmul,ha]
    exact ht
  refine ⟨g * (inclusion F E a)⁻¹,?_,?_⟩
  · rw [← Full.degree_zero_iff,Full.degree_mul,← hd,← Full.degree_mul,
      mul_inv_cancel,Full.degree_one]
  rw [mul_smul,← map_inv,(stabilizer_base F E _).mpr ⟨_,rfl⟩,hg]

/-- Compare the two choices of algebraic closures. Their two images
of u differ by an unramified root of unity fixed by inertia. -/
private theorem conjugate_index (hr : residueDegree F E = 1)
    (ht : ¬ residueCharacteristic F ∣ Module.finrank F E)
    (u : E) (hu : ord E u = 1) (hg : Algebra.adjoin F ({u} : Set E) = ⊤)
    (b : F) (hb : u ^ Module.finrank F E = algebraMap F E b) :
    ∃ s : Points F E → W F, (∀ y, s y ∈ inertia F) ∧
      Function.Injective (fun y => projection F (overfield F E)
        (galoisEmbedding F (overfield F E)) (s y) (algebraMap E (overfield F E) u)) := by
  let L := overfield F E
  let i := galoisEmbedding F L
  let j := closureMap F E
  let π := algebraMap E L u
  have hπ : π ≠ 0 := (map_ne_zero (algebraMap E L)).mpr ((ord_ne_top_iff E).mp (by simp [hu]))
  have hp : π ^ Module.finrank F E = algebraMap F L b := by
    rw [← map_pow,hb,IsScalarTower.algebraMap_apply F E L]
  let z := j π / i π
  have hi := (map_ne_zero i).mpr hπ
  have hz : unramifiedRoot F z := by
    have hprime : (residueCharacteristic F).Prime :=
      CharP.prime_ringChar (ResidueField F)
    refine ⟨_,(hprime.coprime_iff_not_dvd.mpr ht).symm,?_⟩
    rw [div_pow,← map_pow,hp,j.commutes,← i.commutes,← hp,map_pow,div_self (pow_ne_zero _ hi)]
  choose s hs hy using inertia_transporter F E hr
  refine ⟨s,hs,?_⟩
  have he (y : Points F E) : j (y u) = z * i (projection F L i (s y) π) := by
    have h : j (y u) = (s y).val (j π) := by
      calc
        _ = j (((s y) • base F E) u) := by rw [hy]
        _ = _ := projection_apply F L j _ _
    rw [h,projection_apply,← ((mem_inertia F _).mp (hs y)).1 z hz,← map_mul,
      div_mul_cancel₀ _ hi]
  intro y y' h
  apply AlgHom.ext_of_adjoin_eq_top hg
  rintro _ rfl
  apply j.injective
  exact (he y).trans ((congrArg (fun t : L => z * i t) h).trans (he y').symm)

/-- The base vector has the norm-pulled character on the splitting
field. Smooth transport accounts for the choices of closures in the
two inclusions. -/
private theorem norm_eigenvector (χ : ContinuousQuasiChar E) :
    ∃ v : induced F E χ, v ≠ 0 ∧ ∀ h : W (overfield F E),
      (induced F E χ).ρ (inclusion F (overfield F E) h) v =
        (χ.compNorm (recMap (overfield F E) h) : ℂ) • v := by
  let L := overfield F E
  let V := induced F E χ
  letI : IsScalarTower F E (AlgebraicClosure L) :=
    IsScalarTower.to₁₂₄ F E L (AlgebraicClosure L)
  let σ := (closureEquiv F L).symm.trans
    (((closureEquiv E L).restrictScalars F).trans (closureEquiv F E))
  obtain ⟨w,hw⟩ := smooth_transport F σ V (smooth_induced F E χ)
  let D := frame F E
  let b : V := D.basis (lift E χ) D.x
  have hb : b ≠ 0 := (D.basis (lift E χ)).ne_zero _
  have hev (h : W L) : V.ρ (inclusion F E (inclusion E L h)) b =
      (χ.compNorm (recMap L h) : ℂ) • b := by
    change (D.rep (lift E χ)).ρ (D.i _) (D.basis (lift E χ) D.x) = _
    rw [Frame.rep_basis,D.cocycle_i_x,D.i_smul_x,lift_apply,recMap_inclusion]
    rfl
  have hr (h : W L) : V.ρ (w * inclusion F L h) =
      V.ρ (inclusion F E (inclusion E L h) * w) := by
    apply hw
    intro z
    obtain ⟨x,rfl⟩ := (closureEquiv F L).surjective z
    have he (t : AlgebraicClosure L) :
        σ (closureEquiv F L t) = closureEquiv F E (closureEquiv E L t) := by
      change closureEquiv F E (closureEquiv E L ((closureEquiv F L).symm _)) = _
      rw [AlgEquiv.symm_apply_apply]
    rw [inclusion_apply F L,he,he,inclusion_apply F E,inclusion_apply E L]
  have hinj (g : W F) : Function.Injective (V.ρ g) := by
    intro x y h
    have hh := congrArg (V.ρ g⁻¹) h
    rwa [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,inv_mul_cancel,
      map_one,Module.End.one_apply,Module.End.one_apply] at hh
  refine ⟨V.ρ w⁻¹ b,fun h => hb ((hinj w⁻¹) (h.trans (map_zero _).symm)),?_⟩
  intro h
  apply hinj w
  change V.ρ w (V.ρ (inclusion F L h) (V.ρ w⁻¹ b)) = _
  rw [← Module.End.mul_apply,← map_mul,hr,map_mul,Module.End.mul_apply,map_smul,
    ← Module.End.mul_apply (V.ρ w),← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,hev]

section Mackey
variable {G X : Type} [Group G] [Fintype X] (V : FDRep ℂ G)
  (I : Subgroup G) (v : X → V)

private def Separated : Prop :=
  ∀ i j : X, i ≠ j → ∃ g ∈ I, ∃ a : X → ℂ, (∀ l, V.ρ g (v l) = a l • v l) ∧ a i ≠ a j

omit [Fintype X] in
/-- The diagonal operator ρ(g)−aⱼ removes one summand. -/
private theorem isolate (hs : Separated V I v) (U : Submodule ℂ V)
    (hu : ∀ g ∈ I, ∀ w ∈ U, V.ρ g w ∈ U) (s : Finset X) (c : X → ℂ)
    (h : ∑ i ∈ s, c i • v i ∈ U) : ∀ i ∈ s, c i • v i ∈ U := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at h
    have hrest (i : X) (hi : i ∈ s) : c i • v i ∈ U := by
      obtain ⟨g,hg,a,ha,hne⟩ := hs i j (by rintro rfl; contradiction)
      have hcomb := U.sub_mem (hu g hg _ h) (U.smul_mem (a j) h)
      rw [map_add,map_smul,ha,smul_add,smul_comm (c j) (a j),
        add_sub_add_left_eq_sub,map_sum,Finset.smul_sum,← Finset.sum_sub_distrib] at hcomb
      have hm : ∑ l ∈ s, ((a l - a j) * c l) • v l ∈ U := by
        convert hcomb using 1
        apply Finset.sum_congr rfl
        intro l _
        rw [map_smul,ha,smul_comm (c l),← sub_smul,mul_smul]
      have ht := ih (fun l => (a l - a j) * c l) hm i hi
      rw [mul_smul] at ht
      exact (U.smul_mem_iff (sub_ne_zero.mpr hne)).mp ht
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (U.add_mem_iff_left (U.sum_mem hrest)).mp h
    exact hrest _ hi

/-- The diagonal-character case of Mackey's criterion. The translates
of the given line have distinct characters and already fill the dimension.
A nonzero invariant subspace therefore contains the whole orbit. -/
private theorem orbit_irreducible [Nonempty X] (w : V) (hw : w ≠ 0)
    (s : X → G) (hs : ∀ i, s i ∈ I)
    (hd : Fintype.card X = Module.finrank ℂ V)
    (hsep : Separated V I (fun i => V.ρ (s i) w))
    (U : Submodule ℂ V) (hu : ∀ g ∈ I, ∀ z ∈ U, V.ρ g z ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let b := fun i => V.ρ (s i) w
  have hb (i : X) : b i ≠ 0 := by
    intro h
    have he := congrArg (V.ρ (s i)⁻¹) h
    unfold b at he
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at he
    exact hw he
  have hl : LinearIndependent ℂ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hx := isolate V I b hsep ⊥ (by simp) Finset.univ c
      (by simpa only [Submodule.mem_bot] using hc) i (Finset.mem_univ i)
    rw [Submodule.mem_bot] at hx
    exact (smul_eq_zero.mp hx).resolve_right (hb i)
  have htop := hl.span_eq_top_of_card_eq_finrank hd
  by_cases h : w ∈ U
  · right
    apply top_unique
    rw [← htop,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hu _ (hs i) _ h
  left
  apply eq_bot_iff.mpr
  intro z hz
  let B := Module.Basis.mk hl htop.ge
  have he : ∑ i, B.repr z i • b i = z := by simpa only [B,Module.Basis.coe_mk] using B.sum_repr z
  have hmem := isolate V I b hsep U hu Finset.univ (fun i => B.repr z i)
    (by rw [he]; exact hz)
  rw [← he,Submodule.mem_bot]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hc : B.repr z i = 0
  · rw [hc,zero_smul]
  have htt := hu _ (I.inv_mem (hs i)) _ ((U.smul_mem_iff hc).mp (hmem i hi))
  unfold b at htt
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at htt
  exact (h htt).elim

end Mackey

variable (hres : residueDegree F E = 1) (ht : ¬ residueCharacteristic F ∣ Module.finrank F E)
  (χ : ContinuousQuasiChar E) (m : ℕ) (hm : 0 < m)
  (hc : (canonicalLocalQuasiCharData E χ).conductor = m+1)
  (hcop : (Module.finrank F E).Coprime m)

include hres ht hm hc hcop

set_option maxHeartbeats 850000 in
/-- The conjugates on inertia, indexed by the r embeddings of E. -/
theorem tame_inertia : irreducibleOnInertia F (induced F E χ) := by
  let L := overfield F E
  let r := Module.finrank F E
  let V := induced F E χ
  let p := projection F L (galoisEmbedding F L)
  obtain ⟨u,hu,hg,b,hb⟩ := tame_uniformizer F E hres ht
  let π := algebraMap E L u
  have he : ramificationIndex E L = 1 := tame_splitting F E ht u hu hg b hb
  have ho : ord L π = 1 := by rw [ord_algebraMap,he,one_nsmul,hu]
  have hl : IsMultiplicativeConductor L χ.compNorm (m+1) :=
    unramified_conductor E L he χ m hm hc
  obtain ⟨s,hs,hinj⟩ := conjugate_index F E hres ht u hu hg b hb
  obtain ⟨w,hw,hev⟩ := norm_eigenvector F E χ
  letI : Nonempty (Points F E) := ⟨base F E⟩
  have hd : Fintype.card (Points F E) = Module.finrank ℂ V :=
    (CubicEmbeddingRepresentation.card_embeddings_eq_finrank F E L).trans
      (induced_finrank F E χ).symm
  refine ⟨fun U hU => orbit_irreducible V (inertia F) w hw
    (fun i => (s i)⁻¹) (fun i => (inertia F).inv_mem (hs i)) hd ?_ U hU, ?_⟩
  · intro i j hij
    have hp (y : Points F E) : (p (s y) π)^r = algebraMap F L b := by
      rw [← map_pow,← map_pow,hb,← IsScalarTower.algebraMap_apply F E L,AlgEquiv.commutes]
    obtain ⟨v,hv,hne⟩ := separate_conjugates F L r m
      (by rw [residueCharacteristic_extension_eq F L]; exact ht) hm hcop π ho
      (p (s i)) (p (s j)) (projection_mem_lower_zero F L _ (hs i))
      (projection_mem_lower_zero F L _ (hs j)) ((hp i).trans (hp j).symm)
      (hinj.ne hij) χ.compNorm hl
    obtain ⟨a,ha⟩ := (reciprocity L).1 v
    have ha' : a ∈ inertia L := (mem_inertia_iff_recMap_mem_unitGroup L _).mpr
      (by rw [ha]; exact unitFiltration_le_unitGroup L _ hv)
    refine ⟨inclusion F L a,small_inclusion F L ∅ _ (by simpa using (mem_inertia L _).mp ha'),
      fun y => (χ.compNorm (Units.map (p (s y)).toAlgHom.toMonoidHom v) : ℂ),
      ?_,fun h => hne (Units.ext h)⟩
    intro y
    have hconj := inclusion_conjugation F L (s y) a
    have heq : inclusion F L a * (s y)⁻¹ =
        (s y)⁻¹ * inclusion F L (conjugation F L (s y) a) := by
      rw [hconj,← mul_assoc,inv_mul_cancel_left]
    rw [← Module.End.mul_apply,← map_mul,heq,map_mul,Module.End.mul_apply,
      hev,recMap_conjugation F L (s y) a _ hconj,ha,map_smul]
  rw [induced_finrank]
  exact Module.finrank_pos

/-- The first assertion of Lemma 9.3 with its full conductor calculation.
Irreducibility of the Weil representation now follows from inertia. -/
theorem tame_induction :
    smooth F (induced F E χ) ∧ Module.finrank ℂ (induced F E χ) = Module.finrank F E ∧
    Irreducible F (induced F E χ) ∧ irreducibleOnInertia F (induced F E χ) ∧
    artinConductor F (induced F E χ) = m + Module.finrank F E ∧
    swan F (induced F E χ) = m := by
  have hI := tame_inertia F E hres ht χ m hm hc hcop
  have hi : Irreducible F (induced F E χ) :=
    ⟨fun U hU => hI.1 U (fun g _ => hU g),hI.2⟩
  have hd := induced_finrank F E χ
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  have ha : artinConductor F (induced F E χ) = m + Module.finrank F E := by
    have h := artin_induced_of_residueDegree_one F E hres ψ (canonicalLocalQuasiCharData E χ)
    rw [hψ,tame_trace_conductor F E ht ψ hψ,hc,mul_neg_one] at h
    change (artinConductor F (induced F E χ):ℤ) + _ = _ at h
    omega
  refine ⟨smooth_induced F E χ,hd,hi,hI,ha,?_⟩
  rw [swan,induced_no_fixed F E χ (by omega) hi,finrank_bot,Nat.sub_zero,ha,hd,Nat.add_sub_cancel]

end Tame

section Direct

open AffineEtale LaurentEmbedding RankThree GodementJacquet Section17Supercuspidal
  CompactInducedLine Geometry CubicInductionConstant

/-- The value of the unweighted quotient of the two determinant
evaluations, using the stationary proof of Theorem 10.8. -/
theorem epsilon_value (R : Weil k⸨X⸩) (ν : ContinuousQuasiChar k⸨X⸩) :
    (determinantValue R ν : ℂ) =
      weightFactor k (LocalWeil.swan k⸨X⸩ (R.twist ν).rep) *
        (LocalWeil.central k⸨X⸩ (R.twist ν).rep (laurentPsi k) : ℂ) := by
  let U := R.twist ν
  have h := Stationary.determinant_epsilon_three U.rep U.sm U.irr U.dim
  have he : determinantCharacter U.rep (atParameter k) = (R.det * ν^3) (parameterUnit k) := by
    rw [U.det_spec]
    change U.det (LocalWeil.recMap k⸨X⸩ (atParameter k)) = _
    rw [atParameter_rec]
    exact DFunLike.congr_fun (WeilClass.det_twist R.cls ν) _
  dsimp only at h
  rw [he] at h
  rw [determinantValue, Units.val_div_eq_div_val, secondLine, zeroDet_value,
    div_eq_iff (Units.ne_zero _), h, weightFactor, mul_right_comm]

variable (D : Deformation k)

/-- Derive the determinant bound from the single break before evaluating.
This avoids any use of a determinant–epsilon identity in the construction
of the first determinant line. -/
theorem determinant_evaluation (i : ℕ) :
    Evaluable (reduce Geometry.Classical.coeff i) D.determinantFamily := by
  obtain ⟨L,hL⟩ := first_determinant D
  refine L.evaluable _ hL (D.m/3) ?_ i
  intro K _ _ _ y
  change sw (D.fiber y).det ≤ D.m/3
  have ht : 3 * sw (D.fiber y).det < D.m :=
    sigma_det_lt _ _ _ _ (D.sw_inducing y) _ (D.fiber y).det_spec
  omega

/-- Compare the determinant evaluations at the chosen Laurent unit
and its entire relative substitution, separately at each precision.
The point at which we evaluate may lie outside the separable open. -/
theorem determinant_at {K : Type} [Field K] [Finite K] [CharP K 3]
    (y : k[X] →+* K) (g : k⸨X⸩ˣ) :
    let a := Units.map (WittLift.map (y.comp Polynomial.C)).toMonoidHom g
    (D.fiber y).det a = D.line y a := by
  obtain ⟨z,_,hz⟩ := D.open_nonempty
  obtain ⟨G,_,hv⟩ := D.relative_unit g
  apply reduce_ext Geometry.Classical.coeff
  intro i
  let e := reduce Geometry.Classical.coeff i
  have he := (determinant_evaluation D i (Deformation.constantSeries g)).specialize
    (D.xi_evaluation e G) D.locus z hz (by
      intro L _ _ _ t ht
      apply congrArg e
      dsimp only [Deformation.determinantFamily,Deformation.xiFamily]
      rw [(D.match_on_open t ht).1,Deformation.constantSeries_spec,hv L t]) K y
  dsimp only [Deformation.determinantFamily,Deformation.xiFamily] at he
  rw [Deformation.constantSeries_spec,hv K y] at he
  exact he

theorem central_value (ν : ContinuousQuasiChar k⸨X⸩) {K : Type}
    [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :
    (D.weilValue ν y : ℂ) = weightFactor K (D.S ν) *
      (LocalWeil.central K⸨X⸩ ((D.fiber y).twist (baseChange (y.comp Polynomial.C) ν)).rep
        (laurentPsi K) : ℂ) := by
  rw [Deformation.weilValue,epsilon_value,D.twisted_swan]

/-- Specialize the quotient of the epsilon line and the automorphic
line directly. Only after removing their common nonzero weight do we
restore the complex parameter by the two Swan formulas. -/
theorem epsilon_at (ν : ContinuousQuasiChar k⸨X⸩)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) (ha : D.adapted (Deformation.origin k) I χ)
    (s : ℂ) :
    LocalWeil.epsilon k⸨X⸩ ((D.fiber (Deformation.origin k)).twist ν).rep (laurentPsi k) s =
      epsilon k⸨X⸩ (twist k⸨X⸩ (rep I χ) ν) (laurentPsi k) s := by
  obtain ⟨z,_,hz⟩ := D.open_nonempty
  obtain ⟨X,P,u,h⟩ := D.auto_value ν
  have hv : D.weilValue ν (Deformation.origin k) = D.autoValue ν (Deformation.origin k) X P u := by
    apply reduce_ext Geometry.Classical.coeff
    intro i
    let e := reduce Geometry.Classical.coeff i
    refine (D.weil_line e ν (determinant_evaluation D i) (second_symbol_line D ν i)).specialize (D.automorphic_line e ν X P u)
      D.locus z hz ?_ k (Deformation.origin k)
    intro L _ _ _ y hy
    obtain ⟨J,θ,ht,_⟩ := (D.exists_adapted y).2
    obtain ⟨hs,hmatch⟩ := (D.match_on_open y hy).2 J θ ht
    apply congrArg e
    apply Units.ext
    rw [central_value,((h L y).2 J θ ht).2]
    exact congrArg (fun v : ℂˣ => weightFactor L (D.S ν) * (v:ℂ))
      (central_of_match _ (laurentPsi_conductor L) (model J θ hs) _ hmatch _)
  obtain ⟨hP,hv'⟩ := (h k (Deformation.origin k)).2 I χ ha
  have he := congrArg Units.val hv
  rw [central_value,hv',mul_right_inj' (weightFactor_ne_zero _ _)] at he
  have hS := D.twisted_swan ν (Deformation.origin k)
  rw [show (Deformation.origin k).comp Polynomial.C = RingHom.id k from eval_zero_constants,
    baseChange_id] at he hS hP
  rw [weil_factor,hS,epsilon,hP,he]

/-- The two independent comparisons in Theorem 11.6. -/
theorem specialize_deformation : DeformationComparison k := by
  intro D I χ ha hπ
  rw [← D.fiber_zero]
  have hd : (D.fiber (Deformation.origin k)).det = D.line (Deformation.origin k) := by
    apply ContinuousMonoidHom.ext
    intro g
    have h := determinant_at D (Deformation.origin k) g
    rw [← Deformation.constantSeries_spec, Deformation.constantSeries_zero] at h
    exact h
  refine ⟨hd,?_,?_⟩
  · change (model I χ hπ).cls.Scalar (D.fiber (Deformation.origin k)).det
    rw [hd]
    exact model_scalar _ (D.positive _) (D.degree _) D.m (D.beta _) (D.xi _) I χ ha hπ
  intro ν s
  rw [← Auto.cls_twist,Auto.eps_cls _ _ (laurentPsi_conductor k)]
  exact epsilon_at D ν I χ ha s

open LaurentEmbedding.Extension

variable (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
  (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
  (ht : CubicAdapted T hT h3 m β ξ I χ)

include ht in
/-- Theorem unified-large-conductor-comparison on the given adapted type. -/
theorem unified_large_conductor_comparison (hpos : 3 < m) :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hs).cls (parameter m hp c Γ hΓ).cls :=
  large_comparison specialize_deformation T hT h3 m hp c β hprod ξ I χ ht hpos

end Direct

end
end GL3LLC.ManuscriptFourier
