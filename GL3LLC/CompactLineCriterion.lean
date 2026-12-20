import GL3LLC.CompactInducedLine

/-!
# An inducing line from the stabilizer of a character

Let `K` be normal in `G`, and let `I` be the stabilizer of a character
of `K`. The orbit of a nonzero eigenvector over the right cosets of `I`
consists of eigenvectors of distinct weights. When the number of cosets
equals the dimension, these vectors form a basis and the original weight
space is a line. The action of `I` on the line supplies the unique
occurring extension and identifies the representation with its induction.
-/

namespace GL3LLC.CompactLineCriterion

open CompactInducedLine
open scoped Classical

noncomputable section

variable {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The action on the specified vector is given by a character of a subgroup. -/
def Eigen (Λ : Representation ℂ G V) (K : Subgroup G) (φ : K →* ℂˣ) (v : V) : Prop :=
  ∀ k : K, Λ k.val v = (φ k : ℂ) • v

def Occurs (Λ : Representation ℂ G V) (I : Subgroup G) (χ : I →* ℂˣ) : Prop :=
  ∃ v : V, v ≠ 0 ∧ Eigen Λ I χ v

def Extends (K I : Subgroup G) (hKI : K ≤ I) (φ : K →* ℂˣ) (χ : I →* ℂˣ) : Prop :=
  ∀ k : K, χ (Subgroup.inclusion hKI k) = φ k

/-- A joint eigenvector calculation. Applying the difference of an
operator and a scalar to a relation removes one term. -/
private theorem eliminate {α : Type} (A : α → Module.End ℂ V) (w : ι → V)
    (a : ι → α → ℂ) (ha : ∀ i k, A k (w i) = a i k • w i)
    (s : Finset ι) (c : ι → ℂ) (k : α) (b : ℂ) :
    ∑ i ∈ s, (c i * (a i k - b)) • w i =
      A k (∑ i ∈ s, c i • w i) - b • (∑ i ∈ s, c i • w i) := by
  simp only [map_sum, map_smul, ha, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sub, sub_smul, mul_smul, mul_smul, smul_comm (c i) b]

private theorem independent {α : Type} (A : α → Module.End ℂ V) (w : ι → V)
    (a : ι → α → ℂ) (ha : ∀ i k, A k (w i) = a i k • w i)
    (hw : ∀ i, w i ≠ 0) (hd : ∀ i j, i ≠ j → ∃ k, a i k ≠ a j k) :
    LinearIndependent ℂ w := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hc i hi
    by_cases h : ∃ j ∈ s, i ≠ j
    · obtain ⟨j, hj, hij⟩ := h
      obtain ⟨k, hk⟩ := hd i j hij
      have hsum : ∑ z ∈ s.erase j, (c z * (a z k - a j k)) • w z = 0 := by
        rw [Finset.sum_erase _ (by simp), eliminate A w a ha, hc, map_zero, smul_zero, sub_zero]
      exact (mul_eq_zero.mp (ih _ (Finset.erase_ssubset hj) _ hsum i
        (Finset.mem_erase.mpr ⟨hij, hi⟩))).resolve_right (sub_ne_zero.mpr hk)
    · rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => (h ⟨j, hj, hji.symm⟩).elim)] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hw i)

/-- Conjugation preserves the normal subgroup. -/
def conjK (K : Subgroup G) [hK : K.Normal] (g : G) (k : K) : K :=
  ⟨g * k.val * g⁻¹, hK.conj_mem _ k.property g⟩

section Weight

variable (Λ : Representation ℂ G V) (K I : Subgroup G) [K.Normal] (φ : K →* ℂˣ)

theorem translate_eigen (v : V) (hv : Eigen Λ K φ v) (g : G) (k : K) :
    Λ k.val (Λ g⁻¹ v) = (φ (conjK K g k) : ℂ) • Λ g⁻¹ v := by
  rw [← map_smul, ← hv]
  change Λ k.val (Λ g⁻¹ v) = Λ g⁻¹ (Λ (g * k.val * g⁻¹) v)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    mul_assoc g, inv_mul_cancel_left]

private theorem distinct_weights (t : ι → G)
    (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)
    (hout : ∀ g ∉ I, ∃ k : K, φ (conjK K g k) ≠ φ k)
    (i j : ι) (hij : i ≠ j) :
    ∃ k : K, (φ (conjK K (t i) k) : ℂ) ≠ φ (conjK K (t j) k) := by
  obtain ⟨k, hk⟩ := hout (t i * (t j)⁻¹) (fun h => hij (hsep i j h))
  let u := conjK K (t j)⁻¹ k
  have hi : conjK K (t i) u = conjK K (t i * (t j)⁻¹) k := by
    apply Subtype.ext
    simp only [u, conjK, mul_inv_rev, inv_inv, mul_assoc]
  have hj : conjK K (t j) u = k := by
    apply Subtype.ext
    simp [u, conjK, mul_assoc]
  refine ⟨u, fun h => hk ?_⟩
  rw [hi, hj] at h
  exact Units.ext h

/-- Distinct weights make the translates independent before any dimension count. -/
theorem orbit_independent (t : ι → G)
    (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)
    (hout : ∀ g ∉ I, ∃ k : K, φ (conjK K g k) ≠ φ k)
    (v : V) (hv : v ≠ 0) (hφ : Eigen Λ K φ v) :
    LinearIndependent ℂ (fun z => Λ (t z)⁻¹ v) := by
  have hne (z : ι) : Λ (t z)⁻¹ v ≠ 0 := by
    intro h
    apply hv
    rw [← Λ.self_inv_apply (t z) v, h, map_zero]
  exact independent (fun k : K => Λ k.val) (fun z => Λ (t z)⁻¹ v)
    (fun z k => (φ (conjK K (t z) k) : ℂ))
    (fun z k => translate_eigen Λ K φ v hφ (t z) k) hne
    (distinct_weights K I φ t hsep hout)

variable [Fintype ι]

private theorem orbit_basis (t : ι → G)
    (hdim : Module.finrank ℂ V = Fintype.card ι)
    (hcover : ∀ g, ∃ z, g * (t z)⁻¹ ∈ I)
    (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)
    (hout : ∀ g ∉ I, ∃ k : K, φ (conjK K g k) ≠ φ k)
    (v : V) (hv : v ≠ 0) (hφ : Eigen Λ K φ v) :
    ∃ b : Module.Basis ι ℂ V, ∀ z, b z = Λ (t z)⁻¹ v := by
  letI : Nonempty ι := ⟨(hcover 1).choose⟩
  have hli := orbit_independent Λ K I φ t hsep hout v hv hφ
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hdim.symm, fun z => ?_⟩
  simp

/-- Only the basis vector over the identity coset can have nonzero
coordinate in a vector of the original weight. -/
private theorem weight_line (t : ι → G)
    (hcover : ∀ g, ∃ z, g * (t z)⁻¹ ∈ I)
    (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)
    (hout : ∀ g ∉ I, ∃ k : K, φ (conjK K g k) ≠ φ k)
    (v : V) (hv : v ≠ 0) (hφ : Eigen Λ K φ v)
    (b : Module.Basis ι ℂ V) (hb : ∀ z, b z = Λ (t z)⁻¹ v) :
    ∀ w, Eigen Λ K φ w → ∃ a : ℂ, w = a • v := by
  obtain ⟨z, hz⟩ := hcover 1
  rw [one_mul] at hz
  have he (i : ι) (k : K) : Λ k.val (b i) = (φ (conjK K (t i) k) : ℂ) • b i := by
    rw [hb, translate_eigen Λ K φ v hφ]
  have heq (w : V) (hw : Eigen Λ K φ w) : w = b.repr w z • b z := by
    calc
      w = ∑ i, b.repr w i • b i := (b.sum_repr w).symm
      _ = _ := by
        apply Finset.sum_eq_single_of_mem z (Finset.mem_univ _)
        intro i _ hiz
        obtain ⟨k, hk⟩ := hout (t i) (fun hi => hiz (hsep i z (I.mul_mem hi hz)))
        have hs := eliminate (fun k : K => Λ k.val) b
          (fun i k => (φ (conjK K (t i) k) : ℂ)) he Finset.univ
          (fun j => b.repr w j) k (φ k : ℂ)
        rw [b.sum_repr, hw, sub_self] at hs
        have hmul := linearIndependent_iff'.mp b.linearIndependent _ _ hs i (Finset.mem_univ _)
        have hzero : b.repr w i = 0 :=
          (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr fun h => hk (Units.ext h))
        rw [hzero, zero_smul]
  have hne : b.repr v z ≠ 0 := by
    intro h
    exact hv ((heq v hφ).trans (by rw [h, zero_smul]))
  intro w hw
  refine ⟨b.repr w z / b.repr v z, ?_⟩
  calc
    w = b.repr w z • b z := heq w hw
    _ = (b.repr w z / b.repr v z) • (b.repr v z • b z) := by
      rw [smul_smul, div_mul_cancel₀ _ hne]
    _ = _ := by rw [← heq v hφ]

end Weight

section Line

variable (Λ : Representation ℂ G V) (K I : Subgroup G) [K.Normal] (hKI : K ≤ I) (φ : K →* ℂˣ)

private theorem line_character
    (hinv : ∀ g ∈ I, ∀ k : K, φ (conjK K g k) = φ k)
    (v : V) (hv : v ≠ 0) (hφ : Eigen Λ K φ v)
    (hline : ∀ w, Eigen Λ K φ w → ∃ a : ℂ, w = a • v) :
    ∃ χ : I →* ℂˣ, Extends K I hKI φ χ ∧ Eigen Λ I χ v := by
  have hs (i : I) : ∃ a : ℂ, Λ i.val v = a • v := by
    apply hline
    intro k
    have h := translate_eigen Λ K φ v hφ i.val⁻¹ k
    rwa [inv_inv, hinv _ (I.inv_mem i.property)] at h
  choose a ha using hs
  let χ : I →* ℂ :=
    { toFun := a
      map_one' := by
        apply smul_left_injective ℂ hv
        change a 1 • v = (1 : ℂ) • v
        rw [← ha, Subgroup.coe_one, map_one, Module.End.one_apply, one_smul]
      map_mul' := by
        intro i j
        apply smul_left_injective ℂ hv
        change a (i * j) • v = (a i * a j) • v
        rw [← ha, Subgroup.coe_mul, map_mul, Module.End.mul_apply, ha, map_smul, ha,
          mul_smul, smul_comm (a i) (a j)] }
  refine ⟨χ.toHomUnits, fun k => Units.ext ?_, ha⟩
  apply smul_left_injective ℂ hv
  change a (Subgroup.inclusion hKI k) • v = (φ k : ℂ) • v
  rw [← ha, Subgroup.coe_inclusion, hφ]

omit [K.Normal] in
private theorem unique_character (v : V)
    (hline : ∀ w, Eigen Λ K φ w → ∃ a : ℂ, w = a • v)
    (χ : I →* ℂˣ) (hχ : Eigen Λ I χ v)
    (χ' : I →* ℂˣ) (hext : Extends K I hKI φ χ') (hocc : Occurs Λ I χ') : χ' = χ := by
  obtain ⟨w, hw, hw'⟩ := hocc
  have hφw : Eigen Λ K φ w := by
    intro k
    simpa only [Subgroup.coe_inclusion, hext k] using hw' (Subgroup.inclusion hKI k)
  obtain ⟨a, ha⟩ := hline w hφw
  apply MonoidHom.ext
  intro i
  apply Units.ext
  apply smul_left_injective ℂ hw
  change (χ' i : ℂ) • w = (χ i : ℂ) • w
  rw [← hw', ha, map_smul, hχ, smul_comm a (χ i : ℂ)]

end Line

section Induction

variable (Λ : Representation ℂ G V) (I : Subgroup G) (χ : I →* ℂˣ)
  (t : ι → G) (hcover : ∀ g, ∃ z, g * (t z)⁻¹ ∈ I)
  (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)

private def restrictReps : space I χ →ₗ[ℂ] (ι → ℂ) where
  toFun f i := f.val (t i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hcover in
private theorem restrict_injective : Function.Injective (restrictReps I χ t) := by
  intro f g h
  apply Subtype.ext
  funext x
  obtain ⟨z, hz⟩ := hcover x
  let i : I := ⟨_, hz⟩
  have ht : f.val (t z) = g.val (t z) := congrFun h z
  rw [show x = i.val * t z from (inv_mul_cancel_right x (t z)).symm,
    f.property.1, g.property.1, ht]

variable [Fintype ι]

include hcover hsep in
/-- The intertwiner sends the orbit basis to translates of the function
supported on the inducing subgroup. Restriction to the representatives
identifies this map with the coordinate isomorphism of the basis. -/
theorem induced_of_orbit_basis (v : V) (hv : Eigen Λ I χ v)
    (b : Module.Basis ι ℂ V) (hb : ∀ z, b z = Λ (t z)⁻¹ v) :
    IsInduced I χ Λ := by
  let e : space I χ := ⟨coeff I χ, coeff_mem I χ⟩
  let A := b.constr ℂ (fun z => rep I χ (t z)⁻¹ e)
  have hA (z : ι) : A (b z) = rep I χ (t z)⁻¹ e := b.constr_basis _ _ _
  have heq : (restrictReps I χ t).comp A = b.equivFun.toLinearMap := by
    apply b.ext
    intro z
    funext w
    rw [LinearMap.comp_apply, hA, LinearEquiv.coe_coe, Module.Basis.equivFun_self]
    change coeff I χ (t w * (t z)⁻¹) = _
    split
    · rename_i h
      rw [h, mul_inv_cancel, coeff_one]
    · rename_i h
      exact coeff_of_notMem I χ fun hm => h (hsep w z hm).symm
  have hres (x : V) : restrictReps I χ t (A x) = b.equivFun x :=
    LinearMap.congr_fun heq x
  have hbij : Function.Bijective A := by
    constructor
    · intro x y h
      apply b.equivFun.injective
      rw [← hres, ← hres, h]
    · intro f
      refine ⟨b.equivFun.symm (restrictReps I χ t f), restrict_injective I χ t hcover ?_⟩
      rw [hres, LinearEquiv.apply_symm_apply]
  have hev (i : I) : rep I χ i.val e = (χ i : ℂ) • e := by
    apply Subtype.ext
    funext g
    exact (coeff_mul_right I χ g i).trans (mul_comm _ _)
  have horbit (g : G) : A (Λ g v) = rep I χ g e := by
    obtain ⟨z, hz⟩ := hcover g⁻¹
    have hi : t z * g ∈ I := by simpa only [mul_inv_rev, inv_inv] using I.inv_mem hz
    let i : I := ⟨_, hi⟩
    rw [show g = (t z)⁻¹ * i.val from (inv_mul_cancel_left (t z) g).symm,
      map_mul Λ _ i.val, map_mul (rep I χ) _ i.val, Module.End.mul_apply,
      Module.End.mul_apply, hv i, hev i,
      map_smul, map_smul, map_smul, ← hb, hA]
  refine ⟨LinearEquiv.ofBijective A hbij, fun g w => ?_⟩
  have hinter : A.comp (Λ g) = (rep I χ g).comp A := by
    apply b.ext
    intro z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hA, hb, ← Module.End.mul_apply,
      ← map_mul, horbit, map_mul, Module.End.mul_apply]
  exact LinearMap.congr_fun hinter w

end Induction

/-- When the orbit of the character has size equal to the dimension,
the unique extension occurring in the representation induces the whole
representation. -/
theorem criterion [Fintype ι] (Λ : Representation ℂ G V) (K I : Subgroup G) [K.Normal]
    (hKI : K ≤ I) (φ : K →* ℂˣ) (t : ι → G)
    (hdim : Module.finrank ℂ V = Fintype.card ι)
    (hcover : ∀ g, ∃ z, g * (t z)⁻¹ ∈ I)
    (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)
    (hinv : ∀ g ∈ I, ∀ k : K, φ (conjK K g k) = φ k)
    (hout : ∀ g ∉ I, ∃ k : K, φ (conjK K g k) ≠ φ k)
    (v : V) (hv : v ≠ 0) (hφ : Eigen Λ K φ v) :
    ∃ χ : I →* ℂˣ, Extends K I hKI φ χ ∧ Occurs Λ I χ ∧ IsInduced I χ Λ ∧
      ∀ χ', Extends K I hKI φ χ' → Occurs Λ I χ' → χ' = χ := by
  obtain ⟨b, hb⟩ := orbit_basis Λ K I φ t hdim hcover hsep hout v hv hφ
  have hline := weight_line Λ K I φ t hcover hsep hout v hv hφ b hb
  obtain ⟨χ, hext, hχ⟩ := line_character Λ K I hKI φ hinv v hv hφ hline
  exact ⟨χ, hext, ⟨v, hv, hχ⟩, induced_of_orbit_basis Λ I χ t hcover hsep v hχ b hb,
    unique_character Λ K I hKI φ v hline χ hχ⟩

end

end GL3LLC.CompactLineCriterion
