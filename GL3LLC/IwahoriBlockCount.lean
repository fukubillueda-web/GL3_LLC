import GL3LLC.RegularBlockCount
import GL3LLC.IwahoriDigitAction
import GL3LLC.IwahoriRegular
import GL3LLC.Section17AutomorphicCountArithmetic

/-!
# Regular blocks of the finite Iwahori normalizer quotient

The action on the last positive layer permutes residue coordinates
and multiplies each coordinate by a nonzero scalar. Its dual preserves
the regular characters. The regular representation then gives the sum
of the squares of the regular block dimensions.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open IwahoriUnits CubicResidueData ResidualCharThree CompactLineCriterion FiniteIrreducible
open scoped Classical

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π : F) = 1)
  (m : ℕ) (hm : 0 < m) (θ : FiniteAddChar (ResidueField F))

/-- Irreducible classes of the finite normalizer quotient containing a regular weight. -/
abbrev RegularClass :=
  {c : Class (Kbar π m) // Regular (Hbar π m hm) (regularChars π hπ m hm θ) c}

instance finite_regularClass : Finite (RegularClass π hπ m hm θ) := by
  letI := finite_Kbar π m hπ
  unfold RegularClass
  infer_instance

theorem projectU_conj (g : K F) (x : U F (m:ℤ) (by omega)) :
    conjK (Hbar π m hm) (project π m g) (projectU π m hm x) =
      projectU π m hm ⟨_,conj_U_of_mem_K g.property _ x.property⟩ := by
  apply Subtype.ext
  let k : K F := ⟨x.val, U_le_K F _ _ x.property⟩
  change project π m g * project π m k * (project π m g)⁻¹ = project π m (g * k * g⁻¹)
  rw [map_mul, map_mul, map_inv]

/-- Conjugation acts on the coefficients by permuting and rescaling
the three coordinates. In particular the regular characters form a stable set. -/
theorem regularChars_stable : ∀ χ ∈ regularChars π hπ m hm θ, ∀ g : Kbar π m,
    ∃ χ' ∈ regularChars π hπ m hm θ, ∀ k : Hbar π m hm,
      χ' k = χ (conjK (Hbar π m hm) g k) := by
  rintro _ ⟨a,rfl⟩ z
  obtain ⟨g,rfl⟩ := project_surjective π m z
  obtain ⟨σ,c,hc⟩ := digitHom_conj_K π hπ (m:ℤ) (by omega) g.val g.property
  let b : Coeff F := fun j => a (σ.symm j) * c (σ.symm j)
  refine ⟨barChar π hπ m hm θ b,⟨b,rfl⟩,?_⟩
  intro k
  obtain ⟨x,rfl⟩ := projectU_surjective π m hm k
  rw [projectU_conj, barChar_apply, barChar_apply]
  apply Units.ext
  rw [gradedChar_apply, gradedChar_apply]
  apply congrArg θ
  symm
  unfold dotProduct
  apply Fintype.sum_equiv σ
  intro i
  rw [hc x i]
  simp only [b, Equiv.symm_apply_apply, Units.val_mul, mul_assoc]

/-- The sum of the regular isotypic dimensions in the regular representation. -/
theorem regularClass_sum_squares (ht : θ ≠ 1) [ft : Fintype (RegularClass π hπ m hm θ)] :
    (∑ c : RegularClass π hπ m hm θ, c.val.dim ^ 2) =
      3 * (residueCard F - 1)^6 * residueCard F ^ (3 * (m-1)) := by
  letI := finite_Kbar π m hπ
  letI := Fintype.ofFinite (Class (Kbar π m))
  letI := residueFieldFintype F
  letI : Finite (regularChars π hπ m hm θ) := Set.finite_range (barChar π hπ m hm θ)
  have h := regular_sum_squares _ _ (regularChars_stable π hπ m hm θ)
  rw [card_Hbar π m hm hπ, card_regularChars π hπ m hm θ ht, card_Kbar π m hπ] at h
  apply Nat.mul_right_cancel (pow_pos (Nat.zero_lt_of_lt (one_lt_residueCard F)) 3)
  refine Eq.trans ?_ (h.trans ?_)
  · rw [Subsingleton.elim ft (Subtype.fintype
      (Regular (Hbar π m hm) (regularChars π hπ m hm θ)))]
  · rw [show 3 * m = 3 * (m-1) + 3 by omega, pow_add]
    ring

/-- Counting regular irreducible classes from the common block dimension. -/
theorem card_regularClass (ht : θ ≠ 1)
    (hd : ∀ c : RegularClass π hπ m hm θ,
      c.val.dim = (residueCard F - 1)^2 * residueCard F ^ (m-1)) :
    Nat.card (RegularClass π hπ m hm θ) =
      3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  letI := Fintype.ofFinite (RegularClass π hπ m hm θ)
  apply automorphic_normalized_card_of_regular_block_sum (one_lt_residueCard F) hm
  simpa only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card] using regularClass_sum_squares π hπ m hm θ ht

end GL3LLC.IwahoriNormalizer
