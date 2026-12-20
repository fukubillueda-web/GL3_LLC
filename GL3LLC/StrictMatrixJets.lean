import GL3LLC.StrictCoordinates
import GL3LLC.StrictBaseJet
import GL3LLC.StrictExtensionJet

/-!
# Common matrix estimates for the canonical jets

Apply the same change of basis to the norm matrices and the traces.
The determinant comparison is used for the base jets, the comparison
of negative powers for the extension jets.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open CubicResidueData StrictMatrixUniformizer StationaryFieldFormalEvaluation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (g : Group3 F) (hAD : ∀ r x, InIwahoriPower F r (D.embedAt g x) ↔ x ∈ lattice D.E r)
  (l : ℤ) (hc : InIwahoriPower F (l+1)
    (A.embed (A.pi : A.E) - D.embedAt g (D.pi : D.E)))

theorem embedAt_trace (x : D.E) : (D.embedAt g x).trace = Algebra.trace F D.E x := by
  rw [embedAt_apply, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
  exact trace_emb F D.E D.degree D.res D.pi D.uniformizer _

theorem embedAt_det (x : D.E) : (D.embedAt g x).det = Algebra.norm F x := by
  rw [embedAt_apply, Matrix.det_mul, Matrix.det_mul, mul_comm _ (D.embed x).det,
    mul_assoc, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, mul_one]
  exact det_emb F D.E D.degree D.res D.pi D.uniformizer _

noncomputable def piUnit : A.Eˣ := Units.mk0 (A.pi : A.E) A.uniformizer.ne_zero

noncomputable abbrev matrixUnit (e : A.E →ₐ[F] Mat F) :=
  Units.map e.toMonoidHom A.piUnit

theorem matrixUnit_val (e : A.E →ₐ[F] Mat F) :
    (A.matrixUnit e).val = e (A.pi : A.E) := rfl

theorem matrixUnit_zpow (e : A.E →ₐ[F] Mat F) (v : ℤ) :
    ((A.matrixUnit e)^v).val = e ((A.pi : A.E)^v) := by
  unfold matrixUnit
  rw [← map_zpow]
  change e ((A.piUnit^v : A.Eˣ) : A.E) = _
  rw [Units.val_zpow_eq_zpow_val]
  rfl

theorem matrixUnit_mem (e : A.E →ₐ[F] Mat F)
    (he : ∀ r x, InIwahoriPower F r (e x) ↔ x ∈ lattice A.E r) :
    InIwahoriPower F 1 (A.matrixUnit e).val ∧
    InIwahoriPower F (-1) ((A.matrixUnit e)⁻¹).val := by
  constructor
  · rw [matrixUnit_val, he, mem_lattice, ord_uniformizer A.E A.uniformizer]
    simp
  · rw [← zpow_neg_one, matrixUnit_zpow, he, mem_lattice, zpow_neg_one, ord_inv,
      ord_uniformizer A.E A.uniformizer]
    simp

include hAD hc in
theorem zpow_close (v : ℤ) :
    InIwahoriPower F (l+v) (A.embed ((A.pi : A.E)^v) - D.embedAt g ((D.pi : D.E)^v)) := by
  obtain ⟨hP, hi⟩ := A.matrixUnit_mem _ A.layer
  obtain ⟨hQ, hq⟩ := D.matrixUnit_mem _ hAD
  simpa only [one_mul, matrixUnit_zpow] using
    zpow_sub_mem F 1 l _ _ hP hi hQ hq hc v

include hAD hc in
theorem trace_close (v : ℤ) (hv : 0 < l+v) :
    Algebra.trace F A.E ((A.pi : A.E)^v) - Algebra.trace F D.E ((D.pi : D.E)^v) ∈
      lattice F 1 := by
  have h := IwahoriTraceDual.trace_mem F (A.zpow_close D g hAD l hc v)
  rw [Matrix.trace_sub, embedAt_trace] at h
  unfold embed at h
  rw [trace_emb] at h
  exact lattice_antitone F (by omega) h

include hAD hc in
theorem base_close [CharZero F] (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (e : ℤ) (he : 0 < e) (h3F : ord F (3:F) = (e : WithTop ℤ))
    (R : ℕ) (hp : ((R+1:ℕ):ℤ) ≤ e) (p q : ringOfIntegers F)
    (hu : (ValuativeRel.valuation F).IsUniformizer (p:F))
    (hv : (ValuativeRel.valuation F).IsUniformizer (q:F))
    (hn : (p:F) = Algebra.norm F (A.pi : A.E))
    (hn' : (q:F) = Algebra.norm F (D.pi : D.E))
    (i : Fin (R+1)) (hi : 3*(i.val:ℤ) < l) :
    canonicalBaseJetAtRadius F e he h3F R hp (basePsi F ψ hψ) (basePsi_ne_one F ψ hψ)
        ψ hψ p hu i =
    canonicalBaseJetAtRadius F e he h3F R hp (basePsi F ψ hψ) (basePsi_ne_one F ψ hψ)
        ψ hψ q hv i := by
  refine StrictBaseJet.eq F ψ hψ e he h3F R hp p q hu hv
    (A.matrixUnit A.embed) (D.matrixUnit (D.embedAt g)) ?_ ?_
    (D.matrixUnit_mem _ hAD).2 l hc i hi
  · rw [matrixUnit_val, hn]
    exact det_emb F A.E A.degree A.res A.pi A.uniformizer _
  · rw [matrixUnit_val, hn', embedAt_det]

end GL3LLC.CubicParameter
