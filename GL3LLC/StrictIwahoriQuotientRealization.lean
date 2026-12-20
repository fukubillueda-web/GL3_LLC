import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace GL3LLC.StrictIwahoriQuotientRealization

/-!
# Algebraic realization of a finite quotient

The BH/Iwahori input has two logically separate parts.  The local theorem
below proves the algebraic part: a surjective map whose kernel is exactly the
specified radical power induces an equivalence from the ideal quotient.  The
identification of the two field maps with one common ambient quotient is not
assumed away here; it is the separate BH input used by
`StrictIwahoriFiniteJetBridge`.
-/

structure QuotientKernelPresentation (R Q : Type*)
    [CommRing R] [CommRing Q] where
  I : Ideal R
  map : R →+* Q
  map_mem : ∀ {x : R}, x ∈ I → map x = 0
  kernel : ∀ x : R, map x = 0 ↔ x ∈ I
  surjective : Function.Surjective map

namespace QuotientKernelPresentation

variable {R Q : Type*} [CommRing R] [CommRing Q]

noncomputable def ofQuotientEquiv
    (I : Ideal R) (e : (R ⧸ I) ≃+* Q) :
    QuotientKernelPresentation R Q :=
  { I := I
    map := e.toRingHom.comp (Ideal.Quotient.mk I)
    map_mem := by
      intro x hx
      change e (Ideal.Quotient.mk I x) = 0
      simpa using congrArg e (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    kernel := by
      intro x
      constructor
      · intro hx
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply e.injective
        simpa using hx
      · intro hx
        simp [Ideal.Quotient.eq_zero_iff_mem, hx]
    surjective := by
      intro q
      obtain ⟨z, hz⟩ := e.surjective q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨x, by simpa using hz⟩ }

theorem ofQuotientEquiv_map
    (I : Ideal R) (e : (R ⧸ I) ≃+* Q) (x : R) :
    (ofQuotientEquiv I e).map x = e (Ideal.Quotient.mk I x) := by
  rfl

noncomputable def induced
    (D : QuotientKernelPresentation R Q) :
    (R ⧸ D.I) →+* Q :=
  Ideal.Quotient.lift D.I D.map (by
    intro x hx
    exact D.map_mem hx)

theorem induced_mk
    (D : QuotientKernelPresentation R Q) (x : R) :
    D.induced (Ideal.Quotient.mk D.I x) = D.map x := by
  simp [induced]

theorem induced_surjective
    (D : QuotientKernelPresentation R Q) :
    Function.Surjective D.induced := by
  intro q
  obtain ⟨x, rfl⟩ := D.surjective q
  exact ⟨Ideal.Quotient.mk D.I x, D.induced_mk x⟩

theorem induced_injective
    (D : QuotientKernelPresentation R Q) :
    Function.Injective D.induced := by
  intro x y hxy
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
  apply (D.kernel (r - s)).1
  have hmap : D.map r = D.map s := by
    simpa [D.induced_mk] using hxy
  rw [map_sub, hmap, sub_self]

noncomputable def quotientEquiv
    (D : QuotientKernelPresentation R Q) :
    (R ⧸ D.I) ≃+* Q :=
  RingEquiv.ofBijective D.induced
    ⟨D.induced_injective, D.induced_surjective⟩

theorem quotientEquiv_mk
    (D : QuotientKernelPresentation R Q) (x : R) :
    D.quotientEquiv (Ideal.Quotient.mk D.I x) = D.map x := by
  exact D.induced_mk x

theorem ofQuotientEquiv_quotientEquiv
    (I : Ideal R) (e : (R ⧸ I) ≃+* Q) :
    (ofQuotientEquiv I e).quotientEquiv = e := by
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientEquiv_mk]
  exact ofQuotientEquiv_map I e r

end QuotientKernelPresentation

end GL3LLC.StrictIwahoriQuotientRealization
