import GL3LLC.PlaneHeisenberg
import GL3LLC.CompactLineCriterion

/-!
# The dimension of a type from a plane weight

Inside the weight space, the stabilizer acts by commuting operators.
A minimal nonzero invariant subspace consists of simultaneous eigenvectors.
The translates of one such vector are independent by their distinct
weights and span by irreducibility.
-/

namespace GL3LLC.PlaneEigenvector

open CompactLineCriterion

variable {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (Λ : Representation ℂ G V) (K : Subgroup G) [K.Normal] (φ : K →* ℂˣ)
  (I : Subgroup G)

/-- A commutator in the kernel of the plane character acts trivially on
the weight space. A minimal invariant subspace there gives a common line. -/
private theorem simultaneous [FiniteDimensional ℂ V]
    (hinv : ∀ g ∈ I, ∀ k : K, φ (conjK K g k) = φ k)
    (hcomm : ∀ a ∈ I, ∀ b ∈ I, ∃ k : K, a*b = k.val*(b*a) ∧ φ k = 1)
    (hocc : Occurs Λ K φ) :
    ∃ v : V, v ≠ 0 ∧ Eigen Λ K φ v ∧ ∀ a ∈ I, ∃ c : ℂ, Λ a v = c • v := by
  let W := ⨅ k : K, Module.End.eigenspace (Λ k.val) (φ k : ℂ)
  have hw (x : V) : x ∈ W ↔ Eigen Λ K φ x := by
    simp only [W, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Eigen]
  let S : Set (Submodule ℂ V) := {M | M ≠ ⊥ ∧ M ≤ W ∧ ∀ a ∈ I, ∀ x ∈ M, Λ a x ∈ M}
  have hW : W ∈ S := by
    obtain ⟨v, hv, hvφ⟩ := hocc
    refine ⟨(Submodule.ne_bot_iff _).mpr ⟨v, (hw v).mpr hvφ, hv⟩, le_rfl, ?_⟩
    intro a ha x hx
    apply (hw _).mpr
    intro k
    have he := translate_eigen Λ K φ x ((hw _).mp hx) a⁻¹ k
    rwa [inv_inv, hinv _ (I.inv_mem ha)] at he
  obtain ⟨M, ⟨hM, hMW, hstable⟩, hmin⟩ := wellFounded_lt.has_min S ⟨W, hW⟩
  letI : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  refine ⟨v, hv0, (hw v).mp (hMW hv), ?_⟩
  intro a ha
  let A : Module.End ℂ M := (Λ a).restrict (hstable a ha)
  obtain ⟨c, hc⟩ := A.exists_eigenvalue
  let N := M ⊓ Module.End.eigenspace (Λ a) c
  have hN : N ∈ S := by
    obtain ⟨w, hw'⟩ := hc.exists_hasEigenvector
    have he : Λ a w.val = c • w.val := congrArg Subtype.val hw'.apply_eq_smul
    have hn : N ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨w.val, ⟨w.property, Module.End.mem_eigenspace_iff.mpr he⟩, fun h => hw'.2 (Subtype.ext h)⟩
    refine ⟨hn, inf_le_left.trans hMW, ?_⟩
    rintro b hb x ⟨hx, hx'⟩
    refine ⟨hstable b hb x hx, Module.End.mem_eigenspace_iff.mpr ?_⟩
    obtain ⟨k, hk, hk'⟩ := hcomm a ha b hb
    have hφ := (hw _).mp (hMW (hstable (b*a) (I.mul_mem hb ha) x hx))
    rw [← Module.End.mul_apply, ← map_mul, hk, map_mul, Module.End.mul_apply, hφ k, hk',
      Units.val_one, one_smul, map_mul, Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.mp hx', map_smul]
  have he : N = M := eq_of_le_of_not_lt inf_le_left (hmin N hN)
  have hvN : v ∈ N := he.symm ▸ hv
  exact ⟨c, Module.End.mem_eigenspace_iff.mp hvN.2⟩

/-- In an irreducible representation the translates of any nonzero vector span. -/
private theorem orbit_spans (hirr : Λ.IsIrreducible) (v : V) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g : G => Λ g v) = ⊤ := by
  let W := Submodule.span ℂ (Set.range fun g : G => Λ g v)
  have hs (g : G) (x : V) (hx : x ∈ W) : Λ g x ∈ W := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact Submodule.subset_span ⟨g*k, by simp only [map_mul, Module.End.mul_apply]⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  let L : Subrepresentation Λ := ⟨W, fun g _ hx => hs g _ hx⟩
  have hvW : v ∈ W := Submodule.subset_span ⟨1, by simp only [map_one, Module.End.one_apply]⟩
  have hne : L ≠ ⊥ := by
    intro he
    exact ((Submodule.ne_bot_iff W).mpr ⟨v, hvW, hv⟩) (congrArg Subrepresentation.toSubmodule he)
  exact congrArg Subrepresentation.toSubmodule ((hirr.eq_bot_or_eq_top L).resolve_left hne)

/-- Irreducibility supplies the nontriviality needed by `occurs`. -/
theorem nontrivial_of_irreducible (hirr : Λ.IsIrreducible) : Nontrivial V := by
  by_contra hn
  haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
  haveI : Λ.IsIrreducible := hirr
  apply (top_ne_bot : (⊤ : Subrepresentation Λ) ≠ ⊥)
  apply Subrepresentation.toSubmodule_injective
  ext x
  rw [Subsingleton.elim x 0]
  simp

/-- The dimension equals the orbit size when the prescribed weight occurs
and the commutators of its stabilizer lie in its kernel. -/
theorem dimension [Fintype ι] [FiniteDimensional ℂ V] (t : ι → G)
    (hirr : Λ.IsIrreducible)
    (hcover : ∀ g, ∃ z, g * (t z)⁻¹ ∈ I)
    (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)
    (hinv : ∀ g ∈ I, ∀ k : K, φ (conjK K g k) = φ k)
    (hout : ∀ g ∉ I, ∃ k : K, φ (conjK K g k) ≠ φ k)
    (hcomm : ∀ a ∈ I, ∀ b ∈ I, ∃ k : K, a*b = k.val*(b*a) ∧ φ k = 1)
    (hocc : Occurs Λ K φ) : Module.finrank ℂ V = Fintype.card ι := by
  obtain ⟨v, hv, hφ, hs⟩ := simultaneous Λ K φ I hinv hcomm hocc
  have hli := orbit_independent Λ K I φ t hsep hout v hv hφ
  apply Module.finrank_eq_card_basis (Module.Basis.mk hli _)
  rw [← orbit_spans Λ hirr v hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  change Λ g v ∈ _
  obtain ⟨z, hz⟩ := hcover g⁻¹
  have hI : t z * g ∈ I := by simpa only [mul_inv_rev, inv_inv] using I.inv_mem hz
  obtain ⟨c, hc⟩ := hs _ hI
  rw [← inv_mul_cancel_left (t z) g, map_mul Λ _ (t z * g), Module.End.mul_apply, hc,
    map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)

/-- For an invariant character the orbit consists of one point. -/
theorem dimension_one [FiniteDimensional ℂ V] (hirr : Λ.IsIrreducible)
    (hinv : ∀ g, ∀ k : K, φ (conjK K g k) = φ k)
    (hcomm : ∀ a b, ∃ k : K, a*b = k.val*(b*a) ∧ φ k = 1)
    (hocc : Occurs Λ K φ) : Module.finrank ℂ V = 1 :=
  (dimension Λ K φ ⊤ (fun _ : Unit => 1) hirr
    (fun _ => ⟨(), trivial⟩) (fun _ _ _ => Subsingleton.elim _ _)
    (fun g _ => hinv g) (fun _ h => (h trivial).elim)
    (fun a _ b _ => hcomm a b) hocc).trans Fintype.card_unit

end GL3LLC.PlaneEigenvector
