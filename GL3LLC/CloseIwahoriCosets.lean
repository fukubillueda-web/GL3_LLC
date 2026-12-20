import GL3LLC.CloseNormalizer

/-!
# Paired Iwahori coset representatives

Choose representatives on one side and match each in the other
normalizer. Membership in the Iwahori subgroup and congruence modulo
the required positive layer are both preserved.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open IwahoriNormalizer IwahoriUnits

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} (C : Proximity F L n)

/-- Both finite coset spaces admit representatives with the same index
set, each pair matched at the full precision of the comparison. -/
theorem exists_cosets (hn : 0 < n) (S : ℕ) (hs : S < 3*n) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → I F) (b : ι → I L),
      (∀ i, C.Paired ⟨(a i).val,I_le_K F (a i).property⟩
        ⟨(b i).val,I_le_K L (b i).property⟩) ∧
      (∀ i j, (a i).val⁻¹ * (a j).val ∈ U F ((S:ℤ)+1) (by omega) → i = j) ∧
      (∀ g ∈ I F, ∃ i, (a i).val⁻¹ * g ∈ U F ((S:ℤ)+1) (by omega)) ∧
      (∀ i j, (b i).val⁻¹ * (b j).val ∈ U L ((S:ℤ)+1) (by omega) → i = j) ∧
      (∀ g ∈ I L, ∃ i, (b i).val⁻¹ * g ∈ U L ((S:ℤ)+1) (by omega)) := by
  let J := U F ((S:ℤ)+1) (by omega)
  let ι := I F ⧸ J.subgroupOf (I F)
  have hfinite : Finite ι := by
    apply Nat.finite_of_card_ne_zero
    change J.relIndex (I F) ≠ 0
    unfold J
    rw [index_U]
    have hq := one_lt_residueCard F
    have hq' : 0 < residueCard F - 1 := by omega
    have hq'' : 0 < residueCard F := by omega
    positivity
  choose a ha using fun i : ι => QuotientGroup.mk_surjective i
  have hpair (i : ι) : ∃ b : I L, C.Paired
      ⟨(a i).val,I_le_K F (a i).property⟩ ⟨b.val,I_le_K L b.property⟩ := by
    obtain ⟨k,hk⟩ := Paired.total C hn ⟨(a i).val,I_le_K F (a i).property⟩
    exact ⟨⟨k.val,hk.mem_I_iff.mp (a i).property⟩,hk⟩
  choose b hb using hpair
  have hsep (i j : ι) (h : (a i).val⁻¹ * (a j).val ∈ J) : i = j := by
    exact (ha i).symm.trans (((QuotientGroup.eq (a := a i) (b := a j)).mpr h).trans (ha j))
  have hcov (g) (hg : g ∈ I F) : ∃ i, (a i).val⁻¹ * g ∈ J := by
    let i : ι := QuotientGroup.mk (⟨g,hg⟩ : I F)
    exact ⟨i,(QuotientGroup.eq (a := a i) (b := (⟨g,hg⟩ : I F))).mp (ha i)⟩
  refine ⟨ι,Fintype.ofFinite ι,a,b,hb,hsep,hcov,?_,?_⟩
  · intro i j hij
    exact hsep i j ((((hb i).inv.mul (hb j)).mem_U_iff ((S:ℤ)+1)
      (by omega) (by omega)).mpr hij)
  · intro k hk
    obtain ⟨g,hg⟩ := Paired.total C.symm hn ⟨k,I_le_K L hk⟩
    obtain ⟨i,hi⟩ := hcov g.val (hg.mem_I_iff.mp hk)
    exact ⟨i,(((hb i).inv.mul hg.symm).mem_U_iff ((S:ℤ)+1)
      (by omega) (by omega)).mp hi⟩

end GL3LLC.CloseFields.Proximity
