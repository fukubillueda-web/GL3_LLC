import GL3LLC.ManuscriptAudit
import GL3LLC.IwahoriShiftField

/-!
# Trace duality and the common shift in Proposition 17.3

We glue the two characters on the sum of the radical lattices, recover
a trace representative entrywise, and use one common element to compare
the two chains. The argument also allows a trivial character one step
deeper on the second chain, as needed for compact induction.
-/

open LanglandsFirstMainLemma Filter
open scoped Topology

namespace GL3LLC.IwahoriNormalizer.Manuscript

open GodementJacquet Section17IwahoriPowers IwahoriUnits IwahoriDigits CubicResidueData
noncomputable section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem glue {M : Type} [AddCommGroup M] (A B : AddSubgroup M)
    (u v : M →+ Additive ℂˣ) (h : ∀ x, x ∈ A → x ∈ B → u x = v x) :
    ∃ w : M →+ Additive ℂˣ, (∀ x ∈ A, w x = u x) ∧ (∀ x ∈ B, w x = v x) := by
  let f : A × B →+ M := A.subtype.comp (AddMonoidHom.fst _ _) +
    B.subtype.comp (AddMonoidHom.snd _ _)
  let t : A × B →+ Additive ℂˣ :=
    u.comp (A.subtype.comp (AddMonoidHom.fst _ _)) +
    v.comp (B.subtype.comp (AddMonoidHom.snd _ _))
  have hk : f.rangeRestrict.ker ≤ t.ker := by
    rintro ⟨x,y⟩ hxy
    have he : (x:M) + (y:M) = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hxy)
    have hy : (y:M) = -(x:M) := eq_neg_of_add_eq_zero_right he
    have hx : (x:M) ∈ B := by simpa only [hy,neg_neg] using B.neg_mem y.property
    apply AddMonoidHom.mem_ker.mpr
    change u x + v y = 0
    rw [h x x.property hx,hy,map_neg,add_neg_cancel]
  let p := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨t,hk⟩
  letI := complexUnitsDivisible
  obtain ⟨w,hw⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    f.range.subtype f.range.subtype_injective p
  have eq (x : A) (y : B) : w ((x:M) + (y:M)) = u x + v y :=
    (DFunLike.congr_fun hw (f.rangeRestrict (x,y))).trans
      (f.rangeRestrict.liftOfRightInverse_comp_apply _ _ ⟨t,hk⟩ (x,y))
  exact ⟨w,fun x hx => by simpa using eq ⟨x,hx⟩ 0, fun y hy => by simpa using eq 0 ⟨y,hy⟩⟩

private def latticeGroup (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℤ) : AddSubgroup (Mat F) where
  carrier := {X | InIwahoriPower F r X}
  add_mem' := IwahoriUnits.add_mem F
  zero_mem' := fun _ _ => zero_mem _
  neg_mem' := IwahoriUnits.neg_mem F

private def pairing (ψ : LocalAddCharData F) (Y : Mat F) : Mat F →+ Additive ℂˣ :=
  ψ.character.toAddChar.toAddMonoidHom.comp
    ((Matrix.traceAddMonoidHom (Fin 3) F).comp (AddMonoidHom.mulRight Y))

private theorem trace_rep (ψ : LocalAddCharData F) (r : ℤ) (Y : Mat F)
    (w : Mat F →+ Additive ℂˣ) (h : ∀ X ∈ latticeGroup F r, w X = pairing ψ Y X) :
    ∃ Z, w = pairing ψ Z := by
  have one_entry (i j : Fin 3) : ∃ z : F, ∀ a : F,
      (w (Matrix.single i j a)).toMul = ψ.character (a * z) := by
    let f : F →+ Mat F := ⟨⟨Matrix.single i j, by simp⟩,fun a b => Matrix.single_add ..⟩
    let u := w - pairing ψ Y
    let Ψ : AddChar F ℂˣ := AddChar.toAddMonoidHomEquiv.symm (u.comp f)
    have hc : Continuous Ψ := by
      rw [continuous_iff_continuousAt]
      intro x
      have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
        have hsub : Continuous (fun y => y - x) := continuous_id.sub continuous_const
        simpa using hsub.tendsto x
      apply tendsto_const_nhds.congr'
      filter_upwards [ht ((lattice_isOpen F (entryDepth r i j)).mem_nhds (zero_mem _))] with y hy
      have e : Ψ (y - x) = 1 := congrArg Additive.toMul
        (sub_eq_zero.mpr (h _ (IwahoriTraceDual.single_mem F i j hy)))
      rw [AddChar.map_sub_eq_div,div_eq_one] at e
      exact e.symm
    let φ : ContinuousAddChar F := ⟨Ψ,hc⟩
    have he : ∃ c : F, ∀ a : F, Ψ a = ψ.character (c * a) := by
      by_cases hφ : φ = 1
      · exact ⟨0,fun a => by change φ a = _; simp [hφ]⟩
      obtain ⟨n,hn⟩ := exists_isAdditiveConductor F φ hφ
      obtain ⟨c,hc⟩ := AdditiveScale.transitive F ψ ⟨φ,n,hn⟩
      exact ⟨c,fun a => congrArg (fun q : LocalAddCharData F => q.character a) hc⟩
    obtain ⟨c,he⟩ := he
    refine ⟨c + Y j i,fun a => ?_⟩
    have eq : (w (Matrix.single i j a)).toMul /
        ψ.character ((Matrix.single i j a * Y).trace) = ψ.character (c*a) := he a
    rw [Matrix.trace_single_mul,smul_eq_mul,div_eq_iff_eq_mul] at eq
    rw [eq,mul_add,mul_comm a c,ContinuousAddChar.map_add_eq_mul]
  choose z hz using one_entry
  refine ⟨Matrix.of (fun i j => z j i),?_⟩
  apply AddMonoidHom.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Additive.toMul.injective
  change _ = ψ.character ((Matrix.single i j (X i j) * Matrix.of (fun i j => z j i)).trace)
  rw [Matrix.trace_single_mul,smul_eq_mul,Matrix.of_apply,hz]

private def transport (g : Group3 F) : Mat F →+ Mat F :=
  (AddMonoidHom.mulRight (g⁻¹).val).comp (AddMonoidHom.mulLeft g.val)

private theorem pair_conj (ψ : LocalAddCharData F) (g : Group3 F) (X Y : Mat F) :
    pairing ψ (transport g Y) X = pairing ψ Y (transport g⁻¹ X) := by
  change Additive.ofMul (ψ.character (X * (g.val * Y * (g⁻¹).val)).trace) =
    Additive.ofMul (ψ.character (((g⁻¹).val * X * (g⁻¹⁻¹).val) * Y).trace)
  rw [inv_inv,← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

private theorem pair_dual (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (r : ℤ) (X Y : Mat F) (h : ∀ A, InIwahoriPower F r A → pairing ψ X A = pairing ψ Y A) :
    InIwahoriPower F (1-r) (X-Y) := by
  apply (IwahoriTraceDual.trace_dual F ψ hψ r _).mp
  intro A hA
  rw [mul_sub, Matrix.trace_sub]
  change ψ.character.toAddChar _ = 1
  rw [AddChar.map_sub_eq_div, div_eq_one]
  exact congrArg Additive.toMul (h A hA)

/-- The annihilator of the intersection is the sum of the two trace duals.
Equivalently the two dual cosets have a common representative. -/
theorem trace_intersection (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (r s : ℤ) (g : Group3 F) (Y Z : Mat F)
    (h : ∀ X, InIwahoriPower F r X → InIwahoriPower F s (g.val * X * (g⁻¹).val) →
      ψ.character (Y * X).trace = ψ.character (Z * (g.val * X * (g⁻¹).val)).trace) :
    ∃ B : Mat F, InIwahoriPower F (1-r) (B-Y) ∧
      InIwahoriPower F (1-s) (g.val * B * (g⁻¹).val - Z) := by
  let L := (latticeGroup F s).comap (transport g)
  obtain ⟨w,h₁,h₂⟩ := glue (latticeGroup F r) L (pairing ψ Y) (pairing ψ (transport g⁻¹ Z))
    (by
      intro X hX hX'
      rw [pair_conj,inv_inv]
      apply Additive.toMul.injective
      change ψ.character (X * Y).trace = ψ.character ((g.val * X * (g⁻¹).val) * Z).trace
      rw [Matrix.trace_mul_comm,Matrix.trace_mul_comm _ Z]
      exact h X hX hX')
  obtain ⟨B,rfl⟩ := trace_rep ψ r Y w h₁
  refine ⟨B,pair_dual ψ hψ r B Y h₁,pair_dual ψ hψ s (transport g B) Z ?_⟩
  intro X hX
  have ht : transport g (transport g⁻¹ X) = X := by
    change g.val * ((g⁻¹).val * X * (g⁻¹⁻¹).val) * (g⁻¹).val = X
    simp only [inv_inv,← mul_assoc,Units.mul_inv,one_mul,Units.mul_inv_cancel_right]
  rw [pair_conj, h₂ _ (show transport g⁻¹ X ∈ L from
    show transport g (transport g⁻¹ X) ∈ latticeGroup F s from ht.symm ▸ (show X ∈ latticeGroup F s from hX)),
    pair_conj,inv_inv,ht]

variable (π : Fˣ) (hπ : ord F (π : F) = 1)
private theorem triple (A B C : Mat F)
    (a : InIwahoriPower F 0 A) (b : InIwahoriPower F 0 B) (c : InIwahoriPower F 0 C)
    (i : Fin 3) (hi : B i i ∈ lattice F 1) : (A * B * C) i i ∈ lattice F 1 := by
  rw [Matrix.mul_apply]
  apply sum_mem_lattice F
  intro j _
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply sum_mem_lattice F
  intro l _
  by_cases he : l = i ∧ j = i
  · obtain ⟨rfl,rfl⟩ := he
    exact lattice_antitone F (by unfold entryDepth; omega)
      (mul_mem_lattice F (mul_mem_lattice F (a _ _) hi) (c _ _))
  exact lattice_antitone F (by unfold entryDepth; omega)
    (mul_mem_lattice F (mul_mem_lattice F (a _ _) (b _ _)) (c _ _))

private theorem maximal_layer (g : Group3 F) :
    ∃ n : ℤ, InIwahoriPower F n g.val ∧ ¬ InIwahoriPower F (n+1) g.val := by
  obtain ⟨m,hm⟩ := exists_layer F g.val
  have h (s : ℤ) (hs : InIwahoriPower F s g.val) :
      s ≤ unitOrder F (Matrix.GeneralLinearGroup.det g) := by
    have h := det_mem_lattice F hs
    rw [mem_lattice] at h
    change (s : WithTop ℤ) ≤ ord F (Matrix.GeneralLinearGroup.det g : F) at h
    rwa [ord_coe_eq_unitOrder,WithTop.coe_le_coe] at h
  obtain ⟨n,hn,hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => InIwahoriPower F i g.val)
    ⟨_,h⟩ ⟨_,hm⟩
  exact ⟨n,hn,fun hh => (by have := hmax _ hh; omega)⟩

set_option maxHeartbeats 320000 in
include hπ in
/-- Normalize the comparison of two lattice chains to degree zero.
The uniformizer cycles the three one-dimensional graded pieces, so the
comparison vanishes on every piece or is invertible on every piece. -/
theorem common_uniformizer (u g : Group3 F) (hu : HasShift F 1 u)
    (hv : InIwahoriPower F 1 (g * u * g⁻¹).val) : g ∈ K F := by
  obtain ⟨n,hn,hmax⟩ := maximal_layer g
  let p := shift π ^ (-n)
  have hp : HasShift F (-n) p := shift_zpow_layer π hπ _
  let y := p * g
  have hy : InIwahoriPower F 0 y.val := by
    simpa only [y,Units.val_mul,neg_add_cancel] using IwahoriTraceDual.mul_mem F hp.1 hn
  have hy' : ¬ InIwahoriPower F 1 y.val := by
    intro hh
    have hc := IwahoriTraceDual.mul_mem F hp.2 hh
    rw [neg_neg,← Units.val_mul,show p⁻¹ * y = g from inv_mul_cancel_left p g] at hc
    exact hmax hc
  have hv' : InIwahoriPower F 1 (y * u * y⁻¹).val := by
    have he := hp.conj hv
    rw [← Units.val_mul,← Units.val_mul] at he
    rwa [show p * (g * u * g⁻¹) * p⁻¹ = y * u * y⁻¹ by
      simp only [y,mul_inv_rev,mul_assoc]] at he
  let S := shift π
  have hs : HasShift F 1 S := shift_layer π hπ
  let A := S⁻¹ * (y * u * y⁻¹)
  let C := u⁻¹ * S
  have ha : InIwahoriPower F 0 A.val := by
    simpa only [A, Units.val_mul,neg_add_cancel] using IwahoriTraceDual.mul_mem F hs.2 hv'
  have hc : InIwahoriPower F 0 C.val := by
    simpa only [C, Units.val_mul,neg_add_cancel] using IwahoriTraceDual.mul_mem F hu.2 hs.1
  have hcycle (i : Fin 3) (hi : y.val i i ∈ lattice F 1) :
      y.val (i-1) (i-1) ∈ lattice F 1 := by
    have e := triple _ _ _ ha hy hc i hi
    have he : A * y * C = S⁻¹ * y * S := by simp [A,C,mul_assoc]
    rw [← Units.val_mul,← Units.val_mul,he] at e
    have e' : (S⁻¹ * y * S).val i i = y.val (i-1) (i-1) := by
      dsimp only [S]
      rw [Units.val_mul,Units.val_mul,shift_inv_val,shift_val]
      fin_cases i <;> simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,
        show (-1:Fin 3) = 2 by decide]
      all_goals try field_simp
    rwa [e'] at e
  obtain ⟨d,hd,_⟩ := exists_unique_digit F y.val hy
  have hnz (i : Fin 3) : d i ≠ 0 := by
    intro h
    have hi : y.val i i ∈ lattice F 1 := by
      simpa [diag,entryDepth_one,h] using hd i i
    have ha := hcycle _ hi
    have hb := hcycle _ ha
    apply hy'
    intro a b
    by_cases he : a = b
    · subst b
      rw [entryDepth_one,if_pos le_rfl]
      rcases (show a = i ∨ a = i-1 ∨ a = i-1-1 by revert a; fin_cases i <;> decide)
        with rfl|rfl|rfl
      · exact hi
      · exact ha
      · exact hb
    rw [show entryDepth 1 a b = entryDepth 0 a b by unfold entryDepth; omega]
    exact hy a b
  let c : Coeff F := fun i => Units.mk0 _ (hnz i)
  obtain ⟨z,hz,hz'⟩ := trace_coset_shift 0 _ ((mem_I F _).mp (diagUnit_mem F c)) y.val hd
  have he : z = y := Units.ext hz
  rw [he] at hz'
  exact ((K F).mul_mem_cancel_left (show p ∈ K F from ⟨_,hp⟩)).mp ⟨_,hz'⟩

include hπ in
/-- The common cubic element gives a common uniformizer x^a π^b. -/
theorem common_shift (m : ℤ) (hm : ¬ 3 ∣ m) (x g : Group3 F)
    (hx : HasShift F (-m) x) (hg : InIwahoriPower F (-m) (g*x*g⁻¹).val) : g ∈ K F := by
  obtain ⟨a,b,hab⟩ : ∃ (a : ℕ) (b : ℤ), (a:ℤ) * (-m) + b*3 = 1 := by
    rcases show m % 3 = 1 ∨ m % 3 = 2 by omega with h|h
    · exact ⟨2,(2*m+1)/3,by push_cast; omega⟩
    · exact ⟨1,(m+1)/3,by push_cast; omega⟩
  have hπ' : unitOrder F π = 1 := by
    rw [ord_coe_eq_unitOrder] at hπ
    exact WithTop.coe_eq_coe.mp hπ
  let t := scalars F π ^ b
  have ht : HasShift F (b*3) t := by
    simpa only [hπ',mul_one] using (scalar_shift π).zpow b
  have hcomm : Commute g t :=
    (show Commute g (scalars F π) from Units.ext (Algebra.commutes (π:F) g.val).symm).zpow_right b
  have hpow (j : ℕ) : InIwahoriPower F ((j:ℤ)*(-m)) ((g*x*g⁻¹)^j).val := by
    induction j with
    | zero => simpa using one_mem_order F
    | succ j ih =>
      rw [pow_succ,Units.val_mul,Nat.cast_succ,add_mul,one_mul]
      exact IwahoriTraceDual.mul_mem F ih hg
  apply common_uniformizer π hπ (x^a*t) g (hab ▸ (hx.pow a).mul ht)
  have he : g * (x^a*t) * g⁻¹ = (g*x*g⁻¹)^a*t := by
    rw [conj_pow,← mul_assoc, mul_assoc _ t, hcomm.inv_left.eq.symm]
    simp only [mul_assoc]
  rw [he,Units.val_mul,← hab]
  exact IwahoriTraceDual.mul_mem F (hpow a) ht.1

set_option maxHeartbeats 600000 in
/-- Apply the common-element argument to the regular character and a
trivial character at depth r+1 on the translated chain. -/
theorem regular_mem_K (r : ℤ) (hr : 0 < r) (hp : ¬ 3 ∣ r) (θ : FiniteAddChar (ResidueField F))
    (ht : θ ≠ 1) (a : Coeff F) (g : Group3 F)
    (htriv : ∀ x : U F r hr, g * x.val * g⁻¹ ∈ U F (r+1) (by omega) →
      gradedChar π hπ r hr θ a x = 1) : g ∈ K F := by
  obtain ⟨ψ,hψ,hres⟩ := exists_with_residue F θ ht
  have he : basePsi F ψ hψ = θ :=
    basePsi_eq F ψ hψ θ (fun t => by rw [hres,residueMap_teichmuller])
  let Y := (traceRep π r a).val
  obtain ⟨B,hB,hg⟩ := trace_intersection ψ hψ r (r+1) g Y 0 (by
    intro X hx hx'
    let x : U F r hr := ⟨oneAdd F r hr X hx,oneAdd_mem F r hr X hx⟩
    have hy : g * x.val * g⁻¹ ∈ U F (r+1) (by omega) := by
      rw [mem_U]
      simpa only [x,Units.val_mul,oneAdd_val,mul_add,add_mul,mul_one,Units.mul_inv,
        add_sub_cancel_left] using hx'
    have e := htriv x hy
    rw [← he,gradedChar_trace] at e
    simpa only [Y,x, oneAdd_val,add_sub_cancel_left,zero_mul,Matrix.trace_zero,
      ContinuousAddChar.map_zero_eq_one] using e)
  rw [show 1 - r = -r + 1 by omega] at hB
  obtain ⟨x,hx,hs⟩ := trace_coset_shift _ _ (traceRep_shift π hπ r a) B hB
  apply common_shift π hπ r hp x g hs
  rw [Units.val_mul,Units.val_mul,hx]
  rwa [sub_zero,show 1-(r+1) = -r by omega] at hg


open Section17DeterminantDepth in
/-- The three minor bounds giving the Newton polygon of the common element.
For a cubic, ruling out a rational root suffices for irreducibility. -/
theorem newton_bounds (m : ℤ) (x : Group3 F) (hx : HasShift F (-m) x) :
    (∀ z : F, x.val.charpoly.eval z = z^3 - x.val.trace*z^2 +
      secondCoefficient x.val*z - x.val.det) ∧
    x.val.trace ∈ lattice F ((-m + 2)/3) ∧
    secondCoefficient x.val ∈ lattice F ((2 * (-m) + 2)/3) ∧
    ord F x.val.det = ((-m : ℤ) : WithTop ℤ) := by
  refine ⟨?_, IwahoriTraceDual.trace_mem F hx.1,
    IwahoriDeterminantPhase.secondCoefficient_mem F hx.1,hx.det_order⟩
  intro z
  rw [Matrix.eval_charpoly]
  simp [Matrix.det_fin_three, Matrix.scalar_apply,
    Matrix.trace, Fin.sum_univ_three, secondCoefficient]
  ring

open Section17DeterminantDepth Polynomial in
/-- The Newton polygon has just one slope. A root in the base field
would have valuation −m/3, which is impossible. No separability is used. -/
theorem newton_irreducible (m : ℤ) (hp : ¬ 3 ∣ m)
    (x : Group3 F) (hx : HasShift F (-m) x) : Irreducible x.val.charpoly := by
  obtain ⟨he, ht, hu, hd⟩ := newton_bounds m x hx
  apply irreducible_of_degree_le_three_of_not_isRoot
  swap
  · intro z hz
    rw [Polynomial.IsRoot, he] at hz
    have h0 : z ≠ 0 := by
      rintro rfl
      simp at hz
      exact (ord_ne_top_iff F).mp (hd.trans_ne WithTop.coe_ne_top) hz
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr h0)
    have h1 : z ∈ lattice F n := le_of_eq hn
    have h2 : z^2 ∈ lattice F (n+n) := by rw [sq]; exact mul_mem_lattice F h1 h1
    have h3 : ord F (z^3) = (↑(3*n) : WithTop ℤ) := by
      rw [ord_pow, ← hn, show 3 = 2 + 1 from rfl, succ_nsmul, two_nsmul, ← WithTop.coe_add, ← WithTop.coe_add]
      congr 1
      ring
    have ht' := mul_mem_lattice F ht h2
    have hu' := mul_mem_lattice F hu h1
    have hn' : 3*n ≠ -m := fun h => hp ⟨-n,by omega⟩
    rcases lt_or_gt_of_ne hn' with hl | hl
    · have hd' : x.val.det ∈ lattice F (-m) := le_of_eq hd.symm
      have hh : z^3 ∈ lattice F (3*n+1) := by
        rw [show z^3 = x.val.trace*z^2 - secondCoefficient x.val*z + x.val.det by
          linear_combination hz]
        exact add_mem_lattice F (sub_mem_lattice F (lattice_antitone F (by omega) ht')
          (lattice_antitone F (by omega) hu')) (lattice_antitone F (by omega) hd')
      change (↑(3*n+1) : WithTop ℤ) ≤ ord F (z^3) at hh
      rw [h3,WithTop.coe_le_coe] at hh
      omega
    · have hc : z^3 ∈ lattice F (3*n) := le_of_eq h3.symm
      have hh : x.val.det ∈ lattice F (-m+1) := by
        rw [← sub_eq_zero.mp hz]
        exact add_mem_lattice F (sub_mem_lattice F (lattice_antitone F (by omega) hc)
          (lattice_antitone F (by omega) ht')) (lattice_antitone F (by omega) hu')
      change (↑(-m+1) : WithTop ℤ) ≤ ord F x.val.det at hh
      rw [hd,WithTop.coe_le_coe] at hh
      omega
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    decide

include hπ in
/-- Two regular characters agreeing on the intersection of their groups
are represented by the same cubic element in the two coordinate systems. -/
theorem regular_common (r : ℤ) (hp : ¬ 3 ∣ r) (ψ : LocalAddCharData F)
    (hψ : ψ.conductor = -1) (a b : Coeff F) (g : Group3 F)
    (h : ∀ X, InIwahoriPower F r X → InIwahoriPower F r (g.val * X * (g⁻¹).val) →
      ψ.character ((traceRep π r a).val * X).trace =
      ψ.character ((traceRep π r b).val * (g.val * X * (g⁻¹).val)).trace) :
    ∃ x : Group3 F, HasShift F (-r) x ∧ HasShift F (-r) (g*x*g⁻¹) ∧
      Irreducible x.val.charpoly ∧
      Module.finrank F (Algebra.adjoin F ({x.val} : Set (Mat F))) = 3 ∧ g ∈ K F := by
  obtain ⟨B,hB,hg⟩ := trace_intersection ψ hψ r r g _ _ h
  rw [show 1-r = -r+1 by omega] at hB hg
  obtain ⟨x,hx,hs⟩ := trace_coset_shift _ _ (traceRep_shift π hπ r a) B hB
  obtain ⟨y,hy,ht⟩ := trace_coset_shift _ _ (traceRep_shift π hπ r b) _ hg
  have he : y = g*x*g⁻¹ := Units.ext (by rw [hy,Units.val_mul,Units.val_mul,hx])
  rw [he] at ht
  exact ⟨x,hs,ht,newton_irreducible r hp x hs,shift_finrank (-r) (by omega) x hs,common_shift π hπ r hp x g hs ht.1⟩

end
end GL3LLC.IwahoriNormalizer.Manuscript

namespace GL3LLC.IwahoriNormalizer.Manuscript
open GodementJacquet IwahoriUnits IwahoriTopology Section17Supercuspidal
  VectorInduction CompactLineCriterion FiniteIrreducible CubicResidueData

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π : F) = 1)
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m) (θ : FiniteAddChar (ResidueField F)) (ht : θ ≠ 1)
  (A B : Irrep (Kbar π m))
set_option maxHeartbeats 600000 in
include hp ht in
theorem intertwining_regular (ha : Regular (Hbar π m hm) (regularChars π hπ m hm θ) A.cls)
    (g : Group3 F) (hi : IntertwinesAt (K F) (inflate π m A) (inflate π m B) g) : g ∈ K F := by
  obtain ⟨a,v,hv,he⟩ := (regular_vector_iff π hπ m hm θ A).mp ha
  obtain ⟨T,hT,hinter⟩ := hi
  obtain ⟨k,hk⟩ := exists_translate _ (inflate_irr π m A) T hT v hv
  apply ((K F).mul_mem_cancel_right k.property).mp
  have hp' : ¬ (3:ℤ) ∣ (m:ℤ) := by exact_mod_cast hp
  apply regular_mem_K π hπ (m:ℤ) (by exact_mod_cast hm) hp' θ ht a
  intro x hx
  let u : K F := ⟨x.val,U_le_K F _ _ x.property⟩
  let j := k * u * k⁻¹
  have hj : g*j.val*g⁻¹ ∈ U F ((m:ℤ)+1) (by positivity) := by
    simpa only [j,u,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_rev] using hx
  have h := hinter j (U_le_K F _ _ hj) (inflate π m A k v)
  rw [inflate_deep π m hm B _ hj,← Module.End.mul_apply,← map_mul,
    show j * k = k * u by simp [j],map_mul,Module.End.mul_apply] at h
  have hu : inflate π m A u v =
      (gradedChar π hπ (m:ℤ) (by exact_mod_cast hm) θ a x : ℂ) • v := he x
  rw [hu,map_smul,map_smul] at h
  apply Units.ext
  exact smul_left_injective ℂ hk (h.trans (one_smul ℂ _).symm)

include hp ht in
theorem regular_supercuspidal (ha : Regular (Hbar π m hm) (regularChars π hπ m hm θ) A.cls) :
    IsSupercuspidal (rep (K F) (inflate π m A)) := by
  refine ClassicalIntertwining.vector_compact_induction F _ _ (inflate_irr π m A) (isOpen_K F)
    ⟨U F ((m:ℤ)+1) (by omega), isOpen_U F _ _, U_le_K F _ _, inflate_deep π m hm A⟩
    (compact_mod_center_K F) ?_
  exact fun g => ⟨intertwining_regular π hπ m hm hp θ ht A A ha g,intertwining_self π m A g⟩

include hp ht in
theorem induction_injective (ha : Regular (Hbar π m hm) (regularChars π hπ m hm θ) A.cls)
    (e : Representation.Equiv (rep (K F) (inflate π m A)) (rep (K F) (inflate π m B))) :
    A.cls = B.cls := by
  letI := PlaneEigenvector.nontrivial_of_irreducible _ A.irr
  letI := inflate_irr π m A
  letI := inflate_irr π m B
  obtain ⟨g,hg⟩ := intertwines_of_equiv _ _ _ e
  obtain ⟨i⟩ := equiv_of_intertwines _ _ _ g
    (intertwining_regular π hπ m hm hp θ ht A B ha g hg) hg
  apply (Irrep.cls_eq_iff A B).mpr
  refine ⟨Representation.Equiv.mk i.toLinearEquiv ?_⟩
  intro x
  obtain ⟨k,rfl⟩ := project_surjective π m x
  exact LinearMap.ext (i.toIntertwiningMap.isIntertwining _ _ k)

end
end GL3LLC.IwahoriNormalizer.Manuscript

namespace GL3LLC.IwahoriNormalizer.Manuscript
open GodementJacquet RankThree VectorInduction FiniteIrreducible CubicResidueData

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π:F) = 1)
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (θ : FiniteAddChar (ResidueField F)) (ht : θ ≠ 1)

def inducedAuto (c : RegularClass π hπ m hm θ) : Auto F where
  space := space (K F) (inflate π m c.val.out)
  rep := rep (K F) (inflate π m c.val.out)
  superc := regular_supercuspidal π hπ m hm hp θ ht _ (out_regular π hπ m hm θ c)

/-- The scalar acts trivially on every realization of the induced class. -/
theorem inducedAuto_scalar (c : RegularClass π hπ m hm θ) (A : Auto F)
    (he : A.cls = (inducedAuto π hπ m hm hp θ ht c).cls) (v : A.space) :
    A.rep (scalars F π) v = v := by
  obtain ⟨e⟩ := (Auto.cls_eq_iff _ _).mp he
  apply e.toLinearEquiv.injective
  exact (e.toIntertwiningMap.isIntertwining _ _ _ _).trans
    (induction_scalar π m c.val.out (e.toLinearEquiv v))

def regularInduction (c : RegularClass π hπ m hm θ) : NormalizedAuto π m := by
  let A := inducedAuto π hπ m hm hp θ ht c
  refine ⟨A.cls,?_,inducedAuto_scalar π hπ m hm hp θ ht c⟩
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  rw [A.swan_cls ψ hψ]
  refine induction_swan π hπ m hm c.val.out ψ hψ ?_ A.superc
  rw [regularChars_eq π hπ m hm θ ht _ (basePsi_ne_one F ψ hψ)]
  exact out_regular π hπ m hm θ c

theorem regularInduction_injective :
    Function.Injective (regularInduction π hπ m hm hp θ ht) := by
  intro c d h
  obtain ⟨e⟩ := (Auto.cls_eq_iff (inducedAuto π hπ m hm hp θ ht c)
    (inducedAuto π hπ m hm hp θ ht d)).mp (congrArg Subtype.val h)
  apply Subtype.ext
  have he := induction_injective π hπ m hm hp θ ht c.val.out d.val.out
    (out_regular π hπ m hm θ c) e
  simpa only [Irrep.cls,Quotient.out_eq] using he

/-- The exact graph on arbitrary representatives on the two sides. -/
theorem regularInduction_iff (c : RegularClass π hπ m hm θ) (a : NormalizedAuto π m)
    (T : Irrep (Kbar π m)) (htc : T.cls = c.val) (A : Auto F) (haa : A.cls = a.val) :
    regularInduction π hπ m hm hp θ ht c = a ↔
      IsInduced (K F) (inflate π m T) A.rep := by
  have heq (b : NormalizedAuto π m) : b = a ↔ b.val = a.val :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [isInduced_iff_equiv,heq,← haa,eq_comm]
  change A.cls = (inducedAuto π hπ m hm hp θ ht c).cls ↔ _
  rw [Auto.cls_eq_iff]
  obtain ⟨t⟩ := induction_congr π m c.val.out T ((Quotient.out_eq _).trans htc.symm)
  exact ⟨fun ⟨e⟩ => ⟨e.trans t⟩,fun ⟨e⟩ => ⟨e.trans t.symm⟩⟩

variable [CharP (ResidueField F) 3]

theorem regularInduction_fiber (a : NormalizedAuto π m) :
    ∃ c, regularInduction π hπ m hm hp θ ht c = a ∧
      c.val.dim = (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  obtain ⟨A,hA⟩ := Auto.cls_surjective a.val
  have hsw := a.property.1
  rw [← hA,A.swan_cls ψ hψ] at hsw
  obtain ⟨T,hreg,hd,hi⟩ := exists_regular_type π hπ m hm hp ψ hψ (ringChar.eq _ 3)
    A.rep A.superc hsw (a.property.2 A hA)
  rw [regularChars_eq π hπ m hm θ ht _ (basePsi_ne_one F ψ hψ)] at hreg
  let c : RegularClass π hπ m hm θ := ⟨T.cls,hreg⟩
  exact ⟨c,(regularInduction_iff π hπ m hm hp θ ht c a T rfl A hA).mpr hi,hd⟩

/-- Compact induction gives the claimed bijection of isomorphism classes. -/
def regularEquiv : RegularClass π hπ m hm θ ≃ NormalizedAuto π m :=
  Equiv.ofBijective (regularInduction π hπ m hm hp θ ht)
    ⟨regularInduction_injective π hπ m hm hp θ ht,fun a =>
      let ⟨c,hc,_⟩ := regularInduction_fiber π hπ m hm hp θ ht a
      ⟨c,hc⟩⟩

include hp ht in
theorem regular_dimension (c : RegularClass π hπ m hm θ) :
    c.val.dim = (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  obtain ⟨d,h,hd⟩ := regularInduction_fiber π hπ m hm hp θ ht
    (regularInduction π hπ m hm hp θ ht c)
  rwa [regularInduction_injective π hπ m hm hp θ ht h] at hd

include hp ht in
theorem regular_card :
    Nat.card (RegularClass π hπ m hm θ) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) :=
  card_regularClass π hπ m hm θ ht (regular_dimension π hπ m hm hp θ ht)

include hπ hm hp in
theorem automorphic_normalized_count :
    Nat.card (NormalizedAuto π m) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  let θ := basePsi F ψ hψ
  have ht : θ ≠ 1 := basePsi_ne_one F ψ hψ
  rw [← Nat.card_congr (regularEquiv π hπ m hm hp θ ht),regular_card π hπ m hm hp θ ht]

end
end GL3LLC.IwahoriNormalizer.Manuscript
