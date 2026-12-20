import GL3LLC.ManuscriptTraceInduction
import GL3LLC.CubicEmbeddingConjugacy
import GL3LLC.GeneralIwahoriPowers
import GL3LLC.Section17StratumConjugation

/-!
# Proposition 17.3, the fractional ideal argument

The last standard basis vector identifies the cubic field with the
column space. On changing the action by conjugation, the two such
identifications differ by multiplication by an element of the field.
Its order gives the shift of the chain.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.IwahoriNormalizer.Fractional
open GodementJacquet Section17IwahoriPowers Section17IwahoriTrace
open CubicEmbeddingConjugacy Section17StratumConjugation

variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]

private theorem three {r : ℤ} {X : Mat F} :
    InIwahoriPower F r X ↔ GeneralIwahori.InIwahoriPower F 3 r X := by
  simp only [InIwahoriPower, GeneralIwahori.InIwahoriPower,entryDepth,GeneralIwahori.entryDepth]
  norm_num
  simp only [show ∀ a : ℤ, a + 3 - 1 = a + 2 from fun a => by omega]

theorem radical (hd : Module.finrank F E = 3) (hr : residueDegree F E = 1)
    (p : ringOfIntegers E) (hp : (ValuativeRel.valuation E).IsUniformizer (p : E))
    (e : E →ₐ[F] Mat F) (he : InIwahoriPower F 1 (e p)) :
    ∀ z : E, z ∈ lattice E 1 → IsIwahoriRadical F (e z) := by
  intro z hz
  let b := CubicIwahoriBasis.basis F E hd hr p hp
  have h := (CubicIwahoriBasis.mem_lattice_iff F E hd hr p hp 1 z).mp hz
  apply (one_iff_iwahoriRadical F _).mp
  rw [← b.sum_repr z,map_sum]
  intro i j
  rw [Matrix.sum_apply]
  apply sum_mem_lattice F
  intro t _
  rw [map_smul,Matrix.smul_apply,smul_eq_mul]
  have hy : InIwahoriPower F (2 - t.val) (e (b t)) := by
    rw [CubicIwahoriBasis.basis_apply,map_pow]
    fin_cases t
    · simpa [sq] using IwahoriTraceDual.mul_mem F he he
    · simpa using he
    · simpa using (three.mpr (GeneralIwahori.one_mem_order F 3))
  apply lattice_antitone F _ (mul_mem_lattice F (h t) (hy i j))
  unfold entryDepth
  omega

/-- Both chains are fractional ideal chains, with the same translation
at every integer index, including the negative powers. -/
theorem fractional_ideals (hd : Module.finrank F E = 3) (hr : residueDegree F E = 1)
    (e f : E →ₐ[F] Mat F)
    (he : ∀ x, x ∈ lattice E 1 → IsIwahoriRadical F (e x))
    (hf : ∀ x, x ∈ lattice E 1 → IsIwahoriRadical F (f x))
    (g : Group3 F) (hg : ∀ x, g.val * e x = f x * g.val) :
    ∃ (c : E) (n : ℤ), ord E c = (n : WithTop ℤ) ∧
      (∀ z, g.val.mulVec (lastColumn F E e z) = lastColumn F E f (z*c)) ∧
      ∀ j, g.val.mulVec '' GeneralIwahori.chain F 3 j =
        GeneralIwahori.chain F 3 (j+n) := by
  obtain ⟨c,hc⟩ := (lastColumn_bijective F E hd hr f hf).surjective (fun i => g.val i 2)
  have h0 : c ≠ 0 := by
    intro h
    rw [h,map_zero] at hc
    have hh : ((g⁻¹).val * g.val) 2 2 = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [show g.val i 2 = 0 from (congrFun hc i).symm,mul_zero]
    simp at hh
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr h0)
  have ht (z : E) : g.val.mulVec (lastColumn F E e z) = lastColumn F E f (z*c) := by
    ext i
    change (g.val * e z) i 2 = f (z*c) i 2
    rw [hg,map_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun x => f z i j * x) (congrFun hc j).symm
  have hm (a : E →ₐ[F] Mat F) (ha : ∀ x, x ∈ lattice E 1 → IsIwahoriRadical F (a x))
      (j : ℤ) (z : E) :
      lastColumn F E a z ∈ GeneralIwahori.chain F 3 j ↔ z ∈ lattice E j :=
    (last_column_mem_iff F E hd hr a ha j z).symm
  refine ⟨c,n,hn.symm,ht,fun j => Set.ext fun v => ⟨?_,?_⟩⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨z,rfl⟩ := (lastColumn_bijective F E hd hr e he).surjective w
    rw [ht,hm f hf]
    exact mul_mem_lattice E ((hm e he _ _).mp hw) (le_of_eq hn)
  · intro hv
    obtain ⟨z,rfl⟩ := (lastColumn_bijective F E hd hr f hf).surjective v
    refine ⟨lastColumn F E e (z/c),?_,by rw [ht,div_mul_cancel₀ _ h0]⟩
    rw [hm e he,div_mem_lattice_iff E _ _ _ _ hn.symm,add_comm n j]
    exact (hm f hf _ _).mp hv

theorem common_uniformizer (u g : Group3 F) (hu : HasShift F 1 u)
    (hv : InIwahoriPower F 1 (g * u * g⁻¹).val) : g ∈ K F := by
  have hp : ¬ (3 : ℤ) ∣ 1 := by decide
  let A := Algebra.adjoin F ({u.val} : Set (Mat F))
  letI : Field A := (shift_isField 1 hp u hu).toField
  obtain ⟨v,t,l,hv',hr,_,hord⟩ := shift_local 1 hp u hu
  have hd := shift_finrank 1 hp u hu
  have ho : ord A (shiftGenerator u) = 1 := by simpa using hord
  let p : ringOfIntegers A :=
    ⟨shiftGenerator u,(mem_lattice_zero_iff A).mp (by rw [mem_lattice,ho]; norm_num)⟩
  have hpp : (ValuativeRel.valuation A).IsUniformizer (p : A) :=
    (ord_eq_one_iff_isUniformizer A _).mp ho
  let e : A →ₐ[F] Mat F := A.val
  let f := conjugatedEmbedding F g⁻¹ e
  have hf (x : A) : f x = g.val * e x * (g⁻¹).val := by
    simp [f,conjugatedEmbedding]
  have hh (x : A) : g.val * e x = f x * g.val := by
    rw [hf,mul_assoc _ (g⁻¹).val]
    simp
  have hfv : InIwahoriPower F 1 (f p) := by
    rw [hf]
    exact hv
  obtain ⟨_,n,_,_,h⟩ := fractional_ideals hd hr e f
    (radical hd hr p hpp e hu.1) (radical hd hr p hpp f hfv) g hh
  obtain ⟨ha,hb⟩ := (GeneralIwahori.shift_iff F 3 n g).mp h
  exact ⟨n,three.mpr ha,three.mpr hb⟩

/-- Use the Newton bounds to supply the irreducible characteristic
polynomial required in the construction of the shift field. -/
theorem shift_charpoly_irreducible (r : ℤ) (hp : ¬ (3 : ℤ) ∣ r)
    (g : Group3 F) (hg : HasShift F r g) : Irreducible g.val.charpoly :=
  Manuscript.newton_irreducible (-r) (by omega) g (by simpa using hg)

variable (π : Fˣ) (hπ : ord F (π : F) = 1)
include hπ in
/-- Apply the fractional ideal argument to the common unit shift. -/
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
    | zero => simpa using (three.mpr (GeneralIwahori.one_mem_order F 3))
    | succ j ih =>
      rw [pow_succ,Units.val_mul,Nat.cast_succ,add_mul,one_mul]
      exact IwahoriTraceDual.mul_mem F ih hg
  apply common_uniformizer (x^a*t) g (hab ▸ (hx.pow a).mul ht)
  have he : g * (x^a*t) * g⁻¹ = (g*x*g⁻¹)^a*t := by
    rw [conj_pow,← mul_assoc, mul_assoc _ t, hcomm.inv_left.eq.symm]
    simp only [mul_assoc]
  rw [he,Units.val_mul,← hab]
  exact IwahoriTraceDual.mul_mem F (hpow a) ht.1


end GL3LLC.IwahoriNormalizer.Fractional
