import GL3LLC.LocalCompactTower

/-!
# Scalar powers and reduction on FˣK

Separate the power of the uniformizer from the integral matrix.
The extension of an inflated K-type is given by a scalar on the
first factor. In particular the unramified wild extension has
trivial action of the chosen scalar uniformizer.
-/
open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Compact
open GodementJacquet RankThree
noncomputable section
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π:F) = 1)

def combine : Multiplicative ℤ × K F →* centerK F where
  toFun x := ⟨scalar F (π^x.1.toAdd) * includeK F x.2,_,_,rfl⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' := by
    intro x y
    apply Subtype.ext
    change scalar F (π^(x.1.toAdd + y.1.toAdd)) * includeK F (x.2*y.2) = _
    rw [zpow_add,map_mul,map_mul,Subgroup.coe_mul]
    change _ = scalar F (π^x.1.toAdd) * includeK F x.2 *
      (scalar F (π^y.1.toAdd) * includeK F y.2)
    simp only [mul_assoc]
    rw [← mul_assoc (includeK F x.2),← GJ.scalar_commute, mul_assoc]

include hπ in
theorem power_ord (n : ℤ) : ord F ((π^n:Fˣ):F) = (n:WithTop ℤ) := by
  rw [Units.val_zpow_eq_zpow_val,ord_zpow,hπ]
  cases n with
  | ofNat d => simp
  | negSucc d => rw [negSucc_zsmul]; simp [Int.negSucc_eq]

include hπ in
theorem combine_bijective : Function.Bijective (combine F π) := by
  constructor
  · intro x y h
    have e : scalar F (π^x.1.toAdd) * includeK F x.2 =
        scalar F (π^y.1.toAdd) * includeK F y.2 := congrArg Subtype.val h
    have hd := congrArg (fun g : Group3 F => ord F g.val.det) e
    simp only [GJ.scalar_mul,Matrix.det_smul,Fintype.card_fin,ord_mul,ord_pow,
      power_ord F π hπ,GJ.ord_det_K,add_zero,← WithTop.coe_nsmul,nsmul_eq_mul,
      WithTop.coe_eq_coe] at hd
    have h1 : x.1 = y.1 := Multiplicative.toAdd.injective (by omega)
    rw [h1] at e
    apply Prod.ext h1
    apply Units.ext
    ext i j
    exact congrArg (fun g : Group3 F => g.val i j) (mul_left_cancel e)
  · rintro ⟨_,u,k,rfl⟩
    let n := unitOrder F u
    have ht : ord F (↑(u/π^n) : F) = 0 := by
      rw [Units.val_div_eq_div_val,ord_div,ord_coe_eq_unitOrder,power_ord F π hπ,
        ← WithTop.LinearOrderedAddCommGroup.coe_sub,show unitOrder F u - n = 0 from sub_self _,WithTop.coe_zero]
    obtain ⟨l,hl⟩ := GJ.scalar_mem F ht
    refine ⟨(Multiplicative.ofAdd n,l*k),Subtype.ext ?_⟩
    change scalar F (π^n) * includeK F (l*k) = scalar F u * includeK F k
    rw [map_mul,hl,← mul_assoc,← map_mul,mul_div_cancel]

def split : centerK F ≃* Multiplicative ℤ × K F :=
  (MulEquiv.ofBijective (combine F π) (combine_bijective F π hπ)).symm

theorem split_incl (k : K F) : split F π hπ (incl F k) = (1,k) := by
  apply (split F π hπ).symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext
  change includeK F k = scalar F (π^(0:ℤ)) * includeK F k
  simp

def project (r : ℕ) : centerK F →* GM F r :=
  (reduce F r).comp ((MonoidHom.snd _ _).comp (split F π hπ).toMonoidHom)

def extend (c : ℂˣ) : centerK F →* ℂˣ where
  toFun x := c^(split F π hπ x).1.toAdd
  map_one' := by simp
  map_mul' := by intro x y; simp [zpow_add]

theorem project_incl (r : ℕ) (k : K F) : project F π hπ r (incl F k) = reduce F r k := by
  change reduce F r (split F π hπ (incl F k)).2 = _
  rw [split_incl]

theorem extend_incl (c : ℂˣ) (k : K F) : extend F π hπ c (incl F k) = 1 := by
  simp [extend,split_incl]

theorem project_surj {r : ℕ} (hr : 0 < r) : Function.Surjective (project F π hπ r) := by
  intro g
  obtain ⟨k,rfl⟩ := GJ.reduce_onto F hr g
  exact ⟨incl F k,project_incl F π hπ r k⟩


theorem uniformizer (r : ℕ) (c : ℂˣ) :
    ∃ x : centerK F, x.val = scalar F π ∧
      project F π hπ r x = 1 ∧ extend F π hπ c x = c := by
  let y : Multiplicative ℤ × K F := (Multiplicative.ofAdd 1,1)
  refine ⟨(split F π hπ).symm y,?_,?_,?_⟩
  · change scalar F (π^(1:ℤ)) * includeK F 1 = _
    simp
  · change reduce F r (split F π hπ ((split F π hπ).symm y)).2 = _
    rw [MulEquiv.apply_symm_apply]
    exact map_one _
  · change c ^ (split F π hπ ((split F π hπ).symm y)).1.toAdd = _
    rw [MulEquiv.apply_symm_apply]
    exact zpow_one _
variable {r : ℕ} {a : AutoClass F} {V : FDRep ℂ (GM F r)} {c : ℂˣ}
local notation "P" => project F π hπ r
local notation "Z" => extend F π hπ c

/-- The double dual only changes the realization. -/
theorem of_inflated (e : Representation.Equiv a.out.rep (rep (pull P Z V.ρ))) :
    Model F a (FDRep.of (Representation.dual V.ρ)) := by
  refine ⟨pull P Z (Representation.dual (Representation.dual V.ρ)),?_,
    ⟨e.trans (repCongr (pullCongr P Z (bidual V)))⟩⟩
  intro k
  change (Z (incl F k):ℂ) •
    (Representation.dual (Representation.dual V.ρ)) (P (incl F k)) = _
  rw [project_incl,extend_incl,Units.val_one,one_smul]
  rfl

/-- Passage from the actual smaller inducing subgroup to FˣK. -/
theorem of_smaller {H : Subgroup (GM F r)} {W : Type} [AddCommGroup W] [Module ℂ W]
    (hr : 0 < r) (τ : Representation ℂ H W)
    (i : Representation.Equiv V.ρ (rep τ))
    (e : Representation.Equiv a.out.rep (rep (small P Z τ))) :
    Model F a (FDRep.of (Representation.dual V.ρ)) :=
  of_inflated F π hπ (V := V) (c := c)
    ((e.trans (transitive P Z τ (project_surj F π hπ hr)).symm).trans
      (repCongr (pullCongr P Z i.symm)))

end
end GL3LLC.LocalUnram.Compact
