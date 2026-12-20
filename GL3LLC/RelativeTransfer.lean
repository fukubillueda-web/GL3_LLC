import GL3LLC.AffineLocalTransfer
import GL3LLC.AffineFiberBound
import GL3LLC.RelativeSubstitution
import GL3LLC.RelativeSpecialization
import GL3LLC.FourierTameSection

/-!
# Corestriction along a relative Laurent substitution

Over a vertical Laurent field the substitution v ↦ v^N u has
exactly N sheets. The images of the first N powers give the upper
bound and the uniformizer power basis separates the N embeddings.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.RelativeBasis

open AffineEtale LocalWeil LaurentEmbedding
open scoped Classical GL3LLC.CubicNormalOverfield GL3LLC.LocalWeil

noncomputable section

variable {R K : Type} [CommRing R] [IsDomain R] [CharP R 3]
  [Field K] [Finite K] [CharP K 3] (y : R →+* K)
  (N : ℕ) (hN : 0 < N) (hp : ¬ 3 ∣ N) (u : R⟦X⟧) (hu : IsUnit u)

scoped instance diskDomain {R : Type} [CommRing R] [IsDomain R] : IsDomain (Punctured R) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors PowerSeries.X_ne_zero)

def germ (g : W K⸨X⸩) : Loop (genericPoint (Punctured R)) :=
  Loop.transport (path_exists _ (geometricPoint (specialize y))).some
    (galoisLoop (specialize y) g.val)

theorem invertible_degree (R : Type) [CommRing R] [CharP R 3]
    (N : ℕ) (hp : ¬ 3 ∣ N) : IsUnit (N : R) := by
  let f := ZMod.castHom (show 3 ∣ 3 from dvd_refl _) R
  simpa using (isUnit_iff_ne_zero.mpr (show (N : ZMod 3) ≠ 0 from
    mt (ZMod.natCast_eq_zero_iff N 3).mp hp)).map f

abbrev substitution (hN : 0 < N) (hp : ¬ 3 ∣ N) (u : R⟦X⟧) (hu : IsUnit u) :
    Cover (Punctured R) := by
  let h := invertible_degree R N hp
  exact @Cover.mk _ _ (Punctured R) _ (substMap N hN u hu h).toAlgebra
    (substMap_finite N hN u hu h) (substMap_etale N hN u hu h)

def chart (hN : 0 < N) (hp : ¬ 3 ∣ N) (u : R⟦X⟧) (hu : IsUnit u) : Evaluation.Chart K N :=
  ⟨Units.mk0 _ (specialize_ne_zero y N u hu), specialize_order y N u hu,hN,hp⟩

variable {B : Type*} [CommGroup B] [TopologicalSpace B] [ContinuousMul B]

def transfer (hN : 0 < N) (hp : ¬ 3 ∣ N) (u : R⟦X⟧) (hu : IsUnit u)
    (χ : Character (genericPoint (Punctured R)) B) :
    Character (genericPoint (Punctured R)) B :=
  Character.corestrict (A := substitution N hN hp u hu) (t := genericPoint (Punctured R))
    χ (fun b => (path_exists (R := Punctured R) _ (Fiber.point b)).some)

set_option maxHeartbeats 900000 in
theorem transfer_germ (χ : Character (genericPoint (Punctured R)) B)
    (f : K⸨X⸩ˣ →* B)
    (hf : ∀ g : W K⸨X⸩, χ.val (germ y g) = f (recMap K⸨X⸩ g))
    (g : W K⸨X⸩) :
    let T := chart y N hN hp u hu
    (transfer N hN hp u hu χ).val (germ y g) =
      f (Units.map (algebraMap K⸨X⸩ (Extension (T.T : K⸨X⸩) T.positive)).toMonoidHom
        (recMap K⸨X⸩ g)) := by
  let T := chart y N hN hp u hu
  let E := Extension (T.T : K⸨X⸩) T.positive
  letI : IsNonarchimedeanLocalField E := Extension.localField _ T.positive
  letI := T.separable
  let A := substitution N hN hp u hu
  let v : A.S →+* E := specialize y
  have hv (a : Punctured R) : v (@algebraMap (Punctured R) A.S _ _ A.alg a) = algebraMap K⸨X⸩ E (specialize y a) :=
    specialize_subst y N hN u hu _ (substMap_apply N hN u hu (invertible_degree R N hp)) a
  have hc : Nat.card (Fiber (geometricPoint (specialize y)) A) ≤ Module.finrank K⸨X⸩ E := by
    rw [T.degree]
    exact fiber_card_le _ A
      (fun i : Fin N => (algebraMap R⟦X⟧ (Punctured R) PowerSeries.X) ^ i.val)
      (substMap_span N hN u hu (invertible_degree R N hp))
  have hg : ∀ s t : Points K⸨X⸩ E, (∀ a : A.S, s (v a) = t (v a)) → s = t := by
    intro s t h
    let pb := LaurentEmbedding.powerBasis (T.T : K⸨X⸩) T.positive (Extension.identify _ _)
      (Extension.algebraMap_apply _ T.positive)
    apply pb.algHom_ext
    have hx : v (algebraMap R⟦X⟧ (Punctured R) PowerSeries.X) = pb.gen := specialize_X y
    rw [← hx]
    exact h _
  have aux := LocalCover.reciprocity (F := K⸨X⸩) (E := E) (A := A)
    (x := genericPoint (Punctured R)) (specialize y) v hv
    (t := genericPoint (Punctured R)) (path_exists _ (geometricPoint v)).some
    χ (fun b => (path_exists (R := Punctured R) _ (Fiber.point b)).some)
    (path_exists _ (geometricPoint (specialize y))).some hc hg
  exact aux f hf g

end
end GL3LLC.Fourier.RelativeBasis
