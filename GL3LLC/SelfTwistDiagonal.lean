import GL3LLC.SelfTwistBound
import GL3LLC.FiniteGaloisRepresentations

/-!
# Permuted lines and an invariant line of self-twists

For `rem:boundary-primitivity`, the diagonal projection intertwines
conjugation with the permutation action on three coordinates. When
the nine self-twist operators span, some nontrivial character occurs
in these coordinates. By independence of characters the only possible
weights are then the trivial character, that character and its inverse.
-/

namespace GL3LLC.SelfTwist

open CategoryTheory FiniteGaloisRepresentations

variable {G H : Type} [Group G] [Group H]

/-- A system of three lines permuted by the representation. -/
def PermutedLines (V : FDRep ℂ G) : Prop :=
  ∃ b : Module.Basis (Fin 3) ℂ V, ∀ g : G, ∃ σ : Equiv.Perm (Fin 3),
    ∀ j, ∃ a : ℂˣ, V.ρ g (b j) = (a : ℂ) • b (σ j)

private theorem permutation_action (V : FDRep ℂ G) (h : PermutedLines V) :
    ∃ (b : Module.Basis (Fin 3) ℂ V) (p : G →* Equiv.Perm (Fin 3)),
      ∀ g j, ∃ a : ℂˣ, V.ρ g (b j) = (a : ℂ) • b (p g j) := by
  obtain ⟨b, hb⟩ := h
  choose p hp using hb
  have hm (g k : G) : p (g*k) = p g * p k := by
    apply Equiv.Perm.ext
    intro j
    rw [Equiv.Perm.mul_apply]
    obtain ⟨a, ha⟩ := hp (g*k) j
    obtain ⟨u, hu⟩ := hp k j
    obtain ⟨v, hv⟩ := hp g (p k j)
    rw [map_mul, Module.End.mul_apply, hu, map_smul, hv] at ha
    by_contra hn
    have he := congrArg (b.coord (p (g*k) j)) ha
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      if_neg (Ne.symm hn), if_true, smul_eq_mul, mul_zero, mul_one] at he
    exact a.ne_zero he.symm
  exact ⟨b, MonoidHom.mk' p hm, hp⟩

section Weights

variable (p : H → Equiv.Perm (Fin 3))

private def weight (χ : H →* ℂˣ) : Prop :=
  ∃ w : Fin 3 → ℂ, w ≠ 0 ∧ ∀ h j, w ((p h)⁻¹ j) = (χ h : ℂ) * w j

private theorem weight_one : weight p 1 :=
  ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), by simp⟩

private theorem weight_inv (χ : H →* ℂˣ) (hχ : weight p χ) : weight p χ⁻¹ := by
  obtain ⟨w, hw, he⟩ := hχ
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  refine ⟨fun j => (w j)⁻¹, fun h => inv_ne_zero hj (congrFun h j), ?_⟩
  intro h i
  dsimp only
  rw [he, mul_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]

private abbrev Weights := {χ : H →* ℂˣ // weight p χ}

/-- Evaluating any relation at the translates of each coordinate gives
a relation between characters. -/
private theorem weight_bound : ∃ _ : Fintype (Weights p), Fintype.card (Weights p) ≤ 3 := by
  let ψ : Weights p → H →* ℂ := fun χ => (Units.coeHom ℂ).comp χ.val
  have hinj : Function.Injective ψ := by
    intro χ η he
    exact Subtype.ext (MonoidHom.ext fun h => Units.ext (DFunLike.congr_fun he h))
  have hind : LinearIndependent ℂ (fun χ : Weights p => (ψ χ : H → ℂ)) :=
    (linearIndependent_monoidHom H ℂ).comp ψ hinj
  choose w hw he using fun χ : Weights p => χ.property
  have hlin : LinearIndependent ℂ w := by
    rw [linearIndependent_iff'] at hind ⊢
    intro S c hc χ hχ
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hw χ)
    have hsum : ∑ η ∈ S, (c η * w η j) • (ψ η : H → ℂ) = 0 := by
      funext h
      have ht := congrFun hc ((p h)⁻¹ j)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, he] at ht ⊢
      refine Eq.trans (Finset.sum_congr rfl ?_) ht
      intro η _
      change c η * w η j * (η.val h : ℂ) = _
      ac_rfl
    exact (mul_eq_zero.mp (hind S (fun η => c η * w η j) hsum χ hχ)).resolve_right hj
  letI := hlin.finite
  letI := Fintype.ofFinite (Weights p)
  exact ⟨inferInstance, by simpa [Module.finrank_pi] using hlin.fintype_card_le_finrank⟩

private theorem weight_eq_or_inv (χ η : H →* ℂˣ) (hc : χ ^ 3 = 1)
    (hχ : χ ≠ 1) (hη : η ≠ 1) (hw : weight p χ) (hw' : weight p η) :
    η = χ ∨ η = χ⁻¹ := by
  classical
  obtain ⟨fi, hb⟩ := weight_bound p
  let a : Weights p := ⟨1, weight_one p⟩
  let x : Weights p := ⟨χ, hw⟩
  let y : Weights p := ⟨χ⁻¹, weight_inv p χ hw⟩
  have hax : a ≠ x := fun h => hχ (congrArg Subtype.val h.symm)
  have hay : a ≠ y := by
    intro h
    have h' : χ⁻¹ = 1 := congrArg Subtype.val h.symm
    exact hχ ((inv_eq_one (a := χ)).mp h')
  have hxy : x ≠ y := by
    intro h
    have ht : χ * χ = 1 :=
      (mul_eq_one_iff_eq_inv (a := χ) (b := χ)).mpr (congrArg Subtype.val h)
    rw [pow_succ, pow_two, ht, one_mul χ] at hc
    exact hχ hc
  have hfull : ({a, x, y} : Finset (Weights p)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [hax, hay, hxy] using hb
  have hm : (⟨η, hw'⟩ : Weights p) ∈ ({a, x, y} : Finset (Weights p)) :=
    hfull.symm ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · exact (hη (congrArg Subtype.val h)).elim
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

end Weights

section Diagonal

variable (U : FDRep ℂ H) (b : Module.Basis (Fin 3) ℂ U)

private noncomputable def diagonal : Module.End ℂ U →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.pi fun j => (b.coord j).comp (LinearMap.applyₗ (b j))

private theorem diagonal_surjective : Function.Surjective (diagonal U b) := by
  intro w
  refine ⟨b.constr ℂ (fun j => w j • b j), ?_⟩
  funext j
  change b.coord j ((b.constr ℂ (fun k => w k • b k)) (b j)) = w j
  rw [Module.Basis.constr_basis, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply, if_pos rfl, smul_eq_mul, mul_one]

/-- Since the diagonal projection is onto, the trivial self-twist alone
cannot account for all the diagonal entries of a spanning family. -/
private theorem exists_diagonal (hn : Nat.card (X U) = 9) :
    ∃ χ : X U, χ ≠ 1 ∧ diagonal U b (A U χ) ≠ 0 := by
  have hd : Module.finrank ℂ U = 3 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hp : 0 < Module.finrank ℂ U := by omega
  letI := fintype U hp
  have hspan := span_A_eq_top U hp (by rw [← Nat.card_eq_fintype_card, hn, hd]; rfl)
  by_contra! h
  let D := diagonal U b
  have hle : D.range ≤ Submodule.span ℂ {D (A U 1)} := by
    rw [LinearMap.range_le_iff_comap, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨χ, rfl⟩
    change D (A U χ) ∈ Submodule.span ℂ {D (A U 1)}
    by_cases he : χ = 1
    · rw [he]
      exact Submodule.mem_span_singleton_self _
    · rw [show D (A U χ) = 0 from h χ he]
      exact Submodule.zero_mem _
  rw [LinearMap.range_eq_top.mpr (diagonal_surjective U b)] at hle
  have he := eq_top_iff.mpr hle
  have hne : D (A U 1) ≠ 0 := by
    intro hz
    rw [hz, Submodule.span_zero_singleton] at he
    exact bot_ne_top he
  have hf := finrank_span_singleton (K := ℂ) hne
  rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin] at hf
  omega

private theorem coordinate_transport (R : Module.End ℂ U) (σ : Equiv.Perm (Fin 3))
    (a : Fin 3 → ℂˣ) (ha : ∀ j, R (b j) = (a j : ℂ) • b (σ j)) (j : Fin 3) (v : U) :
    b.coord (σ j) (R v) = (a j : ℂ) * b.coord j v := by
  have h : (b.coord (σ j)).comp R = (a j : ℂ) • b.coord j := by
    apply b.ext
    intro k
    rw [LinearMap.comp_apply, ha, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      Module.Basis.repr_self_apply]
    simp only [σ.injective.eq_iff]
    split
    · subst k
      rfl
    · simp
  exact DFunLike.congr_fun h v

private theorem diagonal_weight (q : H → Equiv.Perm (Fin 3))
    (hq : ∀ h j, ∃ a : ℂˣ, U.ρ h (b j) = (a : ℂ) • b (q h j))
    (χ : X U) (hχ : diagonal U b (A U χ) ≠ 0) : weight q χ.val := by
  refine ⟨diagonal U b (A U χ), hχ, ?_⟩
  intro h j
  obtain ⟨k, rfl⟩ := (q h).surjective j
  have hinv : (q h)⁻¹ (q h k) = k := (q h).symm_apply_apply k
  rw [hinv]
  change b.coord k (A U χ (b k)) = (χ.val h : ℂ) * b.coord (q h k) (A U χ (b (q h k)))
  choose a ha using hq h
  have he := congrArg (fun R : Module.End ℂ U => b.coord (q h k) (R (b k)))
    (rho_mul_A U χ h)
  simp only [Module.End.mul_apply, LinearMap.smul_apply, coordinate_transport U b (U.ρ h)
    (q h) a ha, ha, map_smul, smul_eq_mul] at he
  apply mul_left_cancel₀ (a k).ne_zero
  exact he.trans (mul_left_comm _ _ _)

end Diagonal

private theorem weight_conjugate (i : H →* G) (p : G →* Equiv.Perm (Fin 3))
    (g : G) (f : H ≃* H) (hf : ∀ h, i (f h) = g * i h * g⁻¹)
    (χ : H →* ℂˣ) (hw : weight (fun h => p (i h)) χ) :
    weight (fun h => p (i h)) (χ.comp f.toMonoidHom) := by
  obtain ⟨w, hn, he⟩ := hw
  refine ⟨fun j => w (p g j), ?_, ?_⟩
  · intro h
    apply hn
    funext j
    obtain ⟨k, rfl⟩ := (p g).surjective j
    exact congrFun h k
  · intro h j
    have hp : (p (i (f h)))⁻¹ * p g = p g * (p (i h))⁻¹ := by
      rw [hf, map_mul, map_mul, map_inv]
      group
    change w (p g ((p (i h))⁻¹ j)) = (χ (f h) : ℂ) * w (p g j)
    change ∀ h j, w ((p (i h))⁻¹ j) = (χ h : ℂ) * w j at he
    rw [← he, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hp]

/-- A system of three permuted lines forces a conjugation-invariant
order-three subgroup of the self-twist group of the restriction. -/
theorem invariant_line_of_permuted (V : FDRep ℂ G) (i : H →* G) (U : FDRep ℂ H)
    (hi : Nonempty (resRep i V ≅ U)) (hn : Nat.card (X U) = 9)
    (f : G → H ≃* H) (hf : ∀ g h, i (f g h) = g * i h * g⁻¹)
    (hperm : PermutedLines V) :
    ∃ χ : X U, χ ≠ 1 ∧ ∀ g, χ.val.comp (f g).toMonoidHom = χ.val ∨
      χ.val.comp (f g).toMonoidHom = χ.val⁻¹ := by
  obtain ⟨b, p, hp⟩ := permutation_action V hperm
  obtain ⟨j⟩ := hi
  let b' : Module.Basis (Fin 3) ℂ (resRep i V) := b
  let d := b'.map (FDRep.isoToLinearEquiv j)
  have hq (h : H) (k : Fin 3) : ∃ a : ℂˣ, U.ρ h (d k) = (a : ℂ) • d (p (i h) k) := by
    obtain ⟨a, ha⟩ := hp (i h) k
    refine ⟨a, ?_⟩
    have ha' : (resRep i V).ρ h (b' k) = (a : ℂ) • b' (p (i h) k) := ha
    simp only [d, Module.Basis.map_apply, FDRep.Iso.conj_ρ j, LinearEquiv.conj_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ha', map_smul]
  obtain ⟨χ, hχ, he⟩ := exists_diagonal U d hn
  have hw := diagonal_weight U d (fun h => p (i h)) hq χ he
  have hne : χ.val ≠ 1 := fun h => hχ (Subtype.ext h)
  have hc := pow_finrank U χ.val χ.property
  rw [Module.finrank_eq_card_basis d, Fintype.card_fin] at hc
  refine ⟨χ, hχ, fun g => weight_eq_or_inv _ _ _ hc hne ?_ hw
    (weight_conjugate i p g (f g) (hf g) χ.val hw)⟩
  intro ht
  apply hne
  apply MonoidHom.ext
  intro h
  obtain ⟨k, rfl⟩ := (f g).surjective h
  exact DFunLike.congr_fun ht k

end GL3LLC.SelfTwist
