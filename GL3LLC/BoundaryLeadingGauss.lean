import GL3LLC.BoundaryLinear
import GL3LLC.CubicQuadraticGauss

/-!
# The leading Gaussian at the boundary

In the original field the uniformizer matching the new parameter can
differ from the initial uniformizer by a unit. Since the level is even,
this changes the leading residue by a nonzero square. Multiplication
by a square root reindexes the finite sum.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicQuadraticGauss

theorem G_mul_square (k : Type*) [Field k] [Fintype k]
    (Ψ : FiniteAddChar k) (a b : k) (hb : b ≠ 0) :
    G k Ψ (a * b ^ 2) = G k Ψ a := by
  unfold G
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft₀ b hb) (fun x => Ψ (a * x ^ 2)))
  apply Finset.sum_congr rfl
  intro x _
  change Ψ (a * b^2 * x^2) = Ψ (a * (b*x)^2)
  rw [mul_pow, mul_assoc]

end GL3LLC.CubicQuadraticGauss

namespace GL3LLC.CubicParameter

open CubicTwistResidue CubicQuadraticGauss GodementJacquet Section17IwahoriPowers
open CubicResidueData

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (g : Group3 F) (hAD : A.SameAt D g)
  (hc : InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix))
  (a : ResidueField F) (ha : a ≠ 0) (hn : D.Normalized a)

include hm hp hAD hc ha hn in
/-- The leading residues from the two bases represent the same square class. -/
theorem boundary_leading_square :
    ∃ b : ResidueField F, b ≠ 0 ∧
      A.resEquiv.symm (residueMap A.E (leadingUnit A.E A.pi A.uniformizer m A.β A.order)) =
        a * b ^ 2 := by
  have hchar : residueCharacteristic F = 3 := ringChar.eq _ 3
  obtain ⟨p, hp', he, _⟩ := A.boundary_matching_uniformizer D hchar h hm hp g hAD a ha hn hc
  have ho : ord A.E ((A.pi:A.E) / (p:A.E)) = 0 := by
    rw [ord_div, ord_uniformizer A.E A.uniformizer, ord_uniformizer A.E hp']
    simp
  let u : ringOfIntegers A.E :=
    ⟨(A.pi:A.E) / (p:A.E), (mem_lattice_zero_iff A.E).mp (by rw [mem_lattice, ho]; simp)⟩
  have hu : residueMap A.E u ≠ 0 := by
    intro hz
    have hu' : (A.pi:A.E) / (p:A.E) ∈ lattice A.E 1 := (residueMap_eq_zero_iff A.E u).mp hz
    rw [mem_lattice, ho, ← WithTop.coe_zero, WithTop.coe_le_coe] at hu'
    omega
  have hlead : leadingUnit A.E A.pi A.uniformizer m A.β A.order =
      teichmuller A.E (A.resEquiv a) * u^m := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_pow, ← A.teich_base hchar, ← he]
    change A.β * (A.pi:A.E)^m = A.β * (p:A.E)^m * ((A.pi:A.E) / (p:A.E))^m
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m hp'.ne_zero)]
  refine ⟨A.resEquiv.symm (residueMap A.E u) ^ h,
    pow_ne_zero h ((map_ne_zero_iff _ A.resEquiv.symm.injective).mpr hu), ?_⟩
  rw [hlead, map_mul, residueMap_teichmuller, map_pow, map_mul, RingEquiv.symm_apply_apply,
    map_pow, ← pow_mul, mul_comm h 2, ← hm]

include hm hp hAD hc ha hn in
/-- In the low twist range the Gaussian can be computed using the
original uniformizer, without requiring it to be the matching one. -/
theorem boundary_leading_gauss :
    letI := residueFieldFintype F
    G (ResidueField F) (basePsi F ψ hψ) a =
      G (ResidueField F) (basePsi F ψ hψ)
        (A.resEquiv.symm (residueMap A.E (leadingUnit A.E A.pi A.uniformizer m A.β A.order))) := by
  letI := residueFieldFintype F
  obtain ⟨b, hb, he⟩ := A.boundary_leading_square D h hm hp g hAD hc a ha hn
  rw [he, G_mul_square _ _ _ _ hb]

end GL3LLC.CubicParameter
