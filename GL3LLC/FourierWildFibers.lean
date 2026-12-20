import GL3LLC.FourierSecondFamily
import GL3LLC.WildNormal
import GL3LLC.BoundaryCompositum

/-!
# Wild inertia in the two compactly supported Fourier integrands

An upper group of positive index acts through wild inertia. In equal
characteristic three this follows by iterating the cube of a difference
operator in each finite Galois quotient. The resulting criterion for
vanishing wild coinvariants applies to every irreducible constituent of
the two infinity germs, including the zero dual point for the first one.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

section Ramification

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]

/-- A first lower group element acts trivially on every graded piece. -/
private theorem raises (σ : L ≃ₐ[F] L) (hσ : σ ∈ lowerSet F L 1)
    (j : ℤ) (x : L) (hx : x ∈ lattice L j) : σ x - x ∈ lattice L (j+1) := by
  obtain ⟨π,hπ⟩ := exists_ord_eq L 1
  have hu := (ord_eq_one_iff_isUniformizer L π).mp hπ
  have hπ₀ : π ∈ ringOfIntegers L := (ord_nonneg_iff_mem_integer L _).mp (by rw [hπ]; simp)
  let c := Units.mk0 (σ π / π) (div_ne_zero ((map_ne_zero σ).mpr hu.ne_zero) hu.ne_zero)
  have hc : c ∈ unitFiltration L 1 := by
    apply (mem_unitFiltration_succ_iff_sub_mem_lattice L 0 _).mpr
    change σ π / π - 1 ∈ lattice L 1
    rw [div_sub_one hu.ne_zero,div_mem_lattice_iff L _ _ _ _ hπ]
    exact hσ ⟨π,hπ₀⟩
  have hcj : ((c^j : Lˣ) : L) - 1 ∈ lattice L 1 :=
    (mem_unitFiltration_succ_iff_sub_mem_lattice L 0 _).mp
      ((unitFiltration L 1).zpow_mem hc j)
  rw [Units.val_zpow_eq_zpow_val,Units.val_mk0,div_zpow,div_sub_one (zpow_ne_zero _ hu.ne_zero),
    div_mem_lattice_iff L _ _ _ _ (ord_uniformizer_zpow L hu j)] at hcj
  rw [lattice_eq_uniformizer_zpow_smul L hu,Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hy' : σ y ∈ lattice L 0 := by
    rw [mem_lattice,ord_galoisConjugate F L]
    exact hy
  have hd : σ y - y ∈ lattice L 1 :=
    lattice_antitone L (by norm_num) (hσ ⟨y,(mem_lattice_zero_iff L).mp hy⟩)
  have hp : π^j ∈ lattice L j := (mem_lattice L).mpr (ord_uniformizer_zpow L hu j).ge
  have hd' := mul_mem_lattice L hcj hy'
  rw [add_zero] at hd'
  rw [smul_eq_mul,map_mul,map_zpow₀]
  convert add_mem_lattice L hd' (mul_mem_lattice L hp hd) using 1
  ring

variable [CharP F 3]

/-- Cubing raises the order of the displacement strictly until the
point is fixed. The Galois orbit is finite. -/
private theorem power_fixes (σ : L ≃ₐ[F] L) (hσ : σ ∈ lowerSet F L 1)
    (x : L) : ∃ n : ℕ, (σ ^ (3 ^ n : ℕ)) x = x := by
  letI : CharP L 3 := CharP.of_ringHom_of_ne_zero (algebraMap F L) 3 (by decide)
  have hp (n : ℕ) (j : ℤ) (z : L) (hz : z ∈ lattice L j) :
      (σ^n) z - z ∈ lattice L (j+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (σ^n) (σ z - z) ∈ lattice L (j+1) := by
        rw [mem_lattice,ord_galoisConjugate F L]
        exact raises F L σ hσ j z hz
      rw [map_sub] at h
      rw [pow_succ,AlgEquiv.mul_apply]
      simpa only [sub_add_sub_cancel] using add_mem_lattice L h ih
  let τ (n : ℕ) := σ ^ (3^n : ℕ)
  by_contra! hn
  have hs : StrictMono (fun n => ord L (τ n x - x)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp
      (show ord L (τ n x - x) ≠ ⊤ by rw [ne_eq,ord_eq_top_iff,sub_eq_zero]; exact hn n)
    have h : τ n x - x ∈ lattice L j := (mem_lattice L).mpr hj.le
    have h₁ := hp (3^n) _ _ h
    have h₂ := hp (3^n) _ _ h₁
    have he : τ (n+1) x - x =
        τ n (τ n (τ n x - x) - (τ n x - x)) - (τ n (τ n x - x) - (τ n x - x)) := by
      rw [show τ (n+1) = (τ n)^3 by simp only [τ,pow_succ, pow_mul],pow_succ,sq,
        AlgEquiv.mul_apply,AlgEquiv.mul_apply]
      simp only [map_sub]
      have hc : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
      linear_combination (τ n (τ n x) - τ n x) * hc
    rw [← hj,he]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) ((mem_lattice L).mp h₂)
  exact not_injective_infinite_finite τ (fun i j he => hs.injective (by rw [he]))

open IntermediateField in
private theorem upper_fixes_power {r : ℝ} (hr : 0 < r) (g : W F) (hg : g ∈ upperSet F r)
    (z : AlgebraicClosure F) : ∃ n : ℕ, (g ^ (3 ^ n : ℕ)).val z = z := by
  let K := separableClosure F (AlgebraicClosure F)
  letI : CharP K 3 := CharP.of_ringHom_of_ne_zero (algebraMap F K) 3 (by decide)
  letI : CharP (AlgebraicClosure F) 3 :=
    CharP.of_ringHom_of_ne_zero (algebraMap F _) 3 (by decide)
  obtain ⟨k,y,hy⟩ := IsPurelyInseparable.pow_mem K 3 z
  let E := F⟮y⟯
  letI : Module.Finite F E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  let M := normalClosure F E K
  let j : M →ₐ[F] AlgebraicClosure F := K.val.comp M.val
  let t : M := ⟨y, E.le_normalClosure (mem_adjoin_simple_self F y)⟩
  obtain ⟨v,τ,l,e⟩ := BoundaryCompositum.exists_local_structure F M
  have hp : LocalWeil.projection F M j g ∈ lowerSet F M 1 := hg.2 M j 0 (by simpa [herbrandAt] using hr)
  obtain ⟨n,hn⟩ := power_fixes F M _ hp t
  have ht := LocalWeil.projection_apply F M j (g ^ (3^n : ℕ)) t
  rw [map_pow,hn] at ht
  refine ⟨n, iterateFrobenius_inj (AlgebraicClosure F) 3 k ?_⟩
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← hy]
  exact ht.symm

/-- Every positive upper group belongs to wild inertia, using its
description by the open normal quotients of prime-to-three order. -/
theorem upper_mem_wild [CharP (ResidueField F) 3] {r : ℝ} (hr : 0 < r)
    (g : W F) (hg : g ∈ upperSet F r) : g ∈ (wildMap F).range := by
  classical
  refine ⟨⟨⟨g,hg.1⟩, mem_wild_of_power_small F _ ?_⟩,rfl⟩
  intro S
  change ∃ n : ℕ, small F S (g ^ (residueCharacteristic F ^ n : ℕ))
  rw [show residueCharacteristic F = 3 from ringChar.eq _ 3]
  have fixed_pow (s : W F) (z : AlgebraicClosure F) (h : s.val z = z) (n : ℕ) :
      (s^n : W F).val z = z := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ]
      change (s^n : W F).val (s.val z) = z
      rw [h, ih]
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by rw [pow_zero, pow_one]; exact hg.1⟩
  | @insert z S _ ih =>
    obtain ⟨n, hn⟩ := upper_fixes_power F hr g hg z
    obtain ⟨k, hk⟩ := ih
    refine ⟨n+k, ?_, ?_⟩
    · exact ((mem_inertia F _).mp ((inertia F).pow_mem hg.1 _)).1
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [pow_add, pow_mul]
      exact fixed_pow _ _ hn _
    · rw [add_comm n k, pow_add, pow_mul]
      exact fixed_pow _ _ (hk.2 y hy) _

end Ramification


variable {K : Type} [Field K] [Finite K]

/-- Every irreducible constituent has positive Swan conductor. -/
def Germ.Wild (L : Germ K) : Prop := ∀ v ∈ L, 0 < v.ram

private theorem Germ.tame_piece (L : Germ K) (hL : ram L = 0) (v : Piece K)
    (hv : v ∈ L) : v.ram = 0 := by
  induction L with
  | nil => simp at hv
  | cons w L ih =>
    obtain ⟨hw,hL⟩ := Nat.add_eq_zero_iff.mp ((ram_cons w L).symm.trans hL)
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hw
    exact ih hL hv

variable [CharP K 3]

/-- An upper group at index 1/rank already detects the absence
of wild fixed vectors. -/
theorem Piece.no_wild_fixed (v : Piece K) (hv : 0 < v.ram)
    (x : v.V) (hx : ∀ g : wildInertia K⸨X⸩, v.V.ρ (wildMap K⸨X⸩ g) x = x) : x = 0 := by
  have hp : 0 < (Module.finrank ℂ v.V : ℝ) := by exact_mod_cast v.irr.2
  let r : ℝ := 1 / Module.finrank ℂ v.V
  have hr : 0 < r := by unfold r; positivity
  have h : x ∈ upperFixed K⸨X⸩ v.V r := by
    intro g hg
    obtain ⟨u,rfl⟩ := upper_mem_wild K⸨X⸩ hr g hg
    exact hx u
  have hb : upperFixed K⸨X⸩ v.V r = ⊥ := by
    apply (single_break _ _ v.sm v.irr r hr).1.mpr
    unfold r
    rw [div_mul_cancel₀ _ hp.ne']
    exact_mod_cast (show 1 ≤ swan K⸨X⸩ v.V from hv)
  rwa [hb,Submodule.mem_bot] at h

open Representation.Coinvariants in
/-- The subspace of wild coinvariant relations is Weil-stable by
normality. In a positive-Swan irreducible it is nonzero and hence full. -/
theorem Piece.no_wild_coinvariants (v : Piece K) (hv : 0 < v.ram) :
    Subsingleton (Representation.Coinvariants (v.V.ρ.comp (wildMap K⸨X⸩).range.subtype)) := by
  let H := (wildMap K⸨X⸩).range
  let ρ := v.V.ρ.comp H.subtype
  apply (Submodule.Quotient.subsingleton_iff (p := ker ρ)).mpr
  rcases v.irr.1 (ker ρ) (fun g _ hx => le_comap_ker v.V.ρ H g hx) with he | he
  · exfalso
    have hp : 0 < Module.finrank ℂ v.V := v.irr.2
    have ht : swan K⸨X⸩ v.V < 1 := by
      apply (upper_trivial K⸨X⸩ v.V v.sm v.irr 1 (by decide)).mp
      intro g hg
      have hg' : g ∈ H := upper_mem_wild K⸨X⸩ (by positivity) g hg
      apply LinearMap.ext
      intro x
      have h : v.V.ρ g x - x ∈ ker ρ := sub_mem_ker (ρ := ρ) ⟨g,hg'⟩ x
      rw [he,Submodule.mem_bot, sub_eq_zero] at h
      exact h
    exact Nat.not_lt_of_ge hv ht
  exact he

theorem Germ.Wild.coinvariants {L : Germ K} (h : Wild L) (v : Piece K) (hv : v ∈ L) :
    Subsingleton (Representation.Coinvariants (v.V.ρ.comp (wildMap K⸨X⸩).range.subtype)) :=
  v.no_wild_coinvariants (h v hv)

/-- At a dual affine point, including zero, the phase is s times
the inverse parameter at infinity. -/
def affineKernel (s : K) := asChar K (HahnSeries.single (-1) s)

@[simp] theorem affineKernel_zero : affineKernel (0 : K) = 1 := by
  rw [affineKernel,map_zero,asChar_zero]

theorem affineKernel_coe (s : Kˣ) : affineKernel (s : K) = kernel s := rfl

theorem affineKernel_sw_le (s : K) : sw (affineKernel s) ≤ 1 := by
  have h : HahnSeries.single (-1) s ∈ lattice K⸨X⸩ (-(1:ℤ)) := by
    by_cases hs : s = 0
    · simp [hs]
    rw [mem_lattice,ord_laurent (HahnSeries.single_ne_zero hs),HahnSeries.order_single hs]
  have hc := asChar_conductor_le K _ 1 h
  exact Nat.sub_le_iff_le_add.mpr hc

variable {k : Type} [Field k] [Finite k] [CharP k 3]
variable (D : Deformation k) (ν : ContinuousQuasiChar k⸨X⸩) (y : k[X] →+* K)

/-- The rank and Swan conductor remain constant over the affine dual
line since the sole constituent has slope strictly greater than one. -/
theorem first_twisted_spec (s : K) :
    (Piece.tensor (affineKernel s) (sourcePiece D y)).rank = r D.m ∧
    (Piece.tensor (affineKernel s) (sourcePiece D y)).ram = D.m :=
  ⟨(source_spec D y).1,
    (Piece.ram_tensor_high _ _ (source_high D y) (affineKernel_sw_le s)).trans (source_spec D y).2⟩

theorem first_wild (s : K) :
    Germ.Wild ([sourcePiece D y].map (Piece.tensor (affineKernel s))) := by
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  rw [(first_twisted_spec D y s).2]
  exact lt_trans (by decide : 0 < 3) D.hpos

omit [Finite k] [CharP k 3] in
/-- A nonzero kernel turns each tame constituent into one of slope one. -/
theorem second_twisted_spec (C : Family k) (hc : Tame C) (y : k[X] →+* K) (s : Kˣ)
    (v : Piece K) (hv : v ∈ (C K y).map (Piece.tensor (kernel s))) : v.ram = v.rank := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  rw [Piece.ram_tensor_tame _ _ (Germ.tame_piece _ (hc K y) w hw),kernel_sw,
    mul_one,Piece.rank_tensor]

omit [Finite k] [CharP k 3] in
theorem second_wild (C : Family k) (hc : Tame C) (y : k[X] →+* K) (s : Kˣ) :
    Germ.Wild ((C K y).map (Piece.tensor (kernel s))) := by
  intro v hv
  rw [second_twisted_spec C hc y s v hv]
  exact v.irr.2

open Classical

theorem first_wild_family :
    ∃ T : Fixed k, TameFixed T (r D.m) ∧
      Both coeff (spread T) (fun _ _ _ _ y => [sourcePiece D y]) ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (s : K),
        let L := [sourcePiece D y].map (Piece.tensor (affineKernel s))
        Germ.rank L = r D.m ∧ Germ.ram L = D.m ∧ Germ.Wild L := by
  obtain ⟨T,ht,h⟩ := source_family D
  refine ⟨T,ht,h,?_⟩
  intro K _ _ _ y s
  obtain ⟨hr,hw⟩ := first_twisted_spec D y s
  exact ⟨by simp [Germ.rank,hr],by simp [Germ.ram,hw],first_wild D y s⟩

theorem second_wild_family :
    ∃ (T : Fixed k) (C : Family k), TameFixed T (r D.m) ∧ Compatible T ∧ Tame C ∧
      Both coeff (secondInput D ν T) C ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (s : Kˣ),
        let L := (C K y).map (Piece.tensor (kernel s))
        Germ.rank L = D.m ∧ Germ.ram L = D.m ∧ Germ.Wild L ∧
          Germ.ram (secondInput D ν T K y) + Germ.ram L = secondRank D ν := by
  obtain ⟨T,C,ht,hr,hc,H,h₀,hi⟩ := twisted_family D ν
  refine ⟨T,C,ht,hr,hc,⟨H,h₀,hi⟩,?_⟩
  intro K _ _ _ y s
  obtain ⟨hr',hw⟩ := second_input_spec D ν y T ht
  have hrc := (H.expand_rank hi y).trans ((H.expand_rank h₀ y).symm.trans hr')
  dsimp only
  rw [Germ.rank_tensor,Germ.ram_tensor_tame _ (hc K y),kernel_sw,mul_one,hrc,hw]
  exact ⟨rfl,rfl,second_wild C hc y s,add_comm _ _⟩

end
end GL3LLC.Fourier.Geometry
