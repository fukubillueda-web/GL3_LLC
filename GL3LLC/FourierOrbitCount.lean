import GL3LLC.LaumonInverse
import GL3LLC.TameSourceOrbits
import GL3LLC.IdentifiedWeilCount
import GL3LLC.FourierCoordinates

/-!
# The equal-characteristic Fourier orbit count

The inverse carries slope m/3 back to rank |3−m| with Swan m.
After removing unramified lines on each side, the geometric
equivalence tests equality of inertial classes. At these ranks this
is precisely equality of unramified-twist orbits. Finally the
determinant condition picks three members of each cubic orbit.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction CubicResidueData RankThree WeilLevel

noncomputable section

variable (k : Type) [Field k] [Finite k] [CharP k 3]
local notation "B" => k⸨X⸩

namespace WeilLevel

variable {n m : ℕ}

omit [CharP k 3] in
theorem normalized_properties (V : WeilLevel B n m) :
    let μ := normalize k V.rep V.sm V.irr
    let U := twist V.rep μ
    unramified B μ ∧ smooth B U ∧ Irreducible B U ∧ Set.Finite (Set.range U.ρ) ∧
      Module.finrank ℂ U = n ∧ swan B U = m := by
  obtain ⟨hu,hs,hf⟩ := normalize_spec k V.rep V.sm V.irr
  obtain ⟨ψ,_⟩ := exists_conductor_neg_one B
  exact ⟨hu,hs,CubicWeil.irreducible_twist _ _ _ V.irr,hf,
    (finrank_twist _ _).trans V.dim,(swan_unramified _ _ V.sm ψ _ hu).trans V.sw⟩

end WeilLevel

variable (m : ℕ) (hp : ¬ 3 ∣ m)

def forward (hp : ¬ 3 ∣ m) (V : WeilLevel B (r m) m) : WeilLevel B 3 m := by
  have ha := (source_range m hp).1
  have hd := (source_range m hp).2
  have h := transform_simple k standardPsi0 standard_ne_one (source m) V.rep V.sm V.irr
    (by rwa [V.dim,V.sw])
  exact ⟨_,h.1,h.2.1,h.2.2.1.trans (by rwa [V.dim,V.sw]),h.2.2.2.trans V.sw⟩

def backward (hp : ¬ 3 ∣ m) (R : WeilLevel B 3 m) : WeilLevel B (r m) m := by
  have ha := (target_range m hp).1
  have hd := (target_range m hp).2
  have p := normalized_properties k R
  have h := Laumon.inverse_simple k standardPsi0 standard_ne_one (source m) _
    p.2.1 p.2.2.1 p.2.2.2.1 (by rw [p.2.2.2.2.1,p.2.2.2.2.2]; exact ha)
  exact ⟨_,h.1,h.2.1,h.2.2.1.trans (by rw [p.2.2.2.2.1,p.2.2.2.2.2]; exact hd),
    h.2.2.2.trans p.2.2.2.2.2⟩

include hp

theorem forward_iff (V : WeilLevel B (r m) m) (R : WeilLevel B 3 m) :
    (forward k m hp V).cls = R.cls ↔ V.cls = (backward k m hp R).cls := by
  let μ := normalize k V.rep V.sm V.irr
  let ν := normalize k R.rep R.sm R.irr
  obtain ⟨hu,hs,hi,hf,hd,hw⟩ := normalized_properties k V
  obtain ⟨hu',hs',hi',hf',hd',hw'⟩ := normalized_properties k R
  have i := InertiaIso.twist B V.rep μ hu
  have j := InertiaIso.twist B R.rep ν hu'
  have u := InertiaIso.twist B (Laumon.cycles k standardPsi0 (source m) (twist V.rep μ)) μ⁻¹
    (fun g hg => by rw [MonoidHom.inv_apply,show μ g = 1 from hu g hg,inv_one])
  obtain ⟨ψ,_⟩ := exists_conductor_neg_one B
  have v := Laumon.geometric_equivalence k standardPsi0 (source m) (twist R.rep ν)
    standard_ne_one (twist V.rep μ) hs
    (irreducible_inertia B _ ψ hs hi (by rw [hd,hw]; exact r_coprime m hp))
    hf (by rw [hd,hw]; exact (source_range m hp).1) hs'
    (irreducible_inertia B _ ψ hs' hi' (by rw [hd',hw']; exact Nat.prime_three.coprime_iff_not_dvd.mpr hp))
    hf' (by rw [hd',hw']; exact (target_range m hp).1)
  rw [WeilLevel.cls_eq, WeilLevel.cls_eq]
  exact ⟨fun h => i.trans (v.mp ((u.trans h).trans j)),
    fun h => (u.symm.trans (v.mpr (i.symm.trans h))).trans j.symm⟩

theorem forward_eq (V W : WeilLevel B (r m) m) :
    (forward k m hp V).cls = (forward k m hp W).cls ↔ V.cls = W.cls := by
  rw [forward_iff]
  have h := (forward_iff k m hp W (forward k m hp W)).mp rfl
  exact ⟨fun e => e.trans h.symm, fun e => e.trans h⟩

theorem forward_surjective :
    Function.Surjective (fun V => (forward k m hp V).cls) := by
  intro q
  obtain ⟨R,rfl⟩ := Quotient.exists_rep q
  exact ⟨backward k m hp R,(forward_iff k m hp _ R).mpr rfl⟩

/-- The actual transform of the Fourier construction on source orbits. -/
def fourierOrbitEquiv (hp : ¬ 3 ∣ m) :
    Orbits B (r m) m ≃ Orbits B 3 m :=
  Equiv.ofBijective (Quotient.lift (fun V => (forward k m hp V).cls)
    (fun V W h => (forward_eq k m hp V W).mpr (Quotient.sound h))) (by
    constructor
    · intro a b
      obtain ⟨V,rfl⟩ := Quotient.exists_rep a
      obtain ⟨W,rfl⟩ := Quotient.exists_rep b
      exact (forward_eq k m hp V W).mp
    · intro q
      obtain ⟨V,h⟩ := forward_surjective k m hp q
      exact ⟨V.cls,h⟩)

/-- Enumerate the rank-three twist orbits by the finite tame pairs. -/
def tameOrbitEquiv (hp : ¬ 3 ∣ m) :
    TamePair.Classes k (r m) (r_pos m hp) m ≃ WeilTwistOrbits B m :=
  let hm := Nat.pos_of_ne_zero (show m ≠ 0 from fun h => hp (h.symm ▸ dvd_zero _))
  ((TamePair.inductionEquiv k (r m) (r_pos m hp) (r_prime_to_three m hp) m hm
    (r_coprime m hp)).trans (fourierOrbitEquiv k m hp)).trans (orbitEquiv B m hp)

theorem fourier_orbit_count :
    Nat.card (WeilTwistOrbits B m) = (residueCard B - 1)^2 * residueCard B ^ (m-1) := by
  have hm := Nat.pos_of_ne_zero (show m ≠ 0 from fun h => hp (h.symm ▸ dvd_zero _))
  exact (Nat.card_congr (tameOrbitEquiv k m hp).symm).trans
    (TamePair.card k (r m) (r_pos m hp) (r_prime_to_three m hp) m hm (r_coprime m hp))

theorem fourier_normalized_laurent (π : Bˣ) (hπ : ord B (π : B) = 1) :
    Nat.card (NormalizedWeil π m) = 3 * (residueCard B - 1)^2 * residueCard B ^ (m-1) := by
  rw [normalizedWeil_card_orbits π hπ m hp, fourier_orbit_count k m hp,mul_assoc]

/-- The equal-characteristic count, independently of characteristic
zero approximation or any matching theorem. -/
theorem fourier_normalized_count {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP F 3] (π : Fˣ) (hπ : ord F (π : F) = 1) :
    Nat.card (NormalizedWeil π m) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  letI : CharP (ResidueField F) 3 := CharP.of_ringHom_of_ne_zero (residueMap F) 3 (by decide)
  let a := (coordinates F π hπ).symm
  have h : ord (ResidueField F)⸨X⸩ (a.units π : (ResidueField F)⸨X⸩) = 1 := by
    rw [LocalIdentification.units_coe, a.order, hπ]
  have he : residueCard F = residueCard (ResidueField F)⸨X⸩ := by
    letI := residueFieldFintype F
    letI := residueFieldFintype (ResidueField F)⸨X⸩
    exact Fintype.card_congr a.residueEquiv.toEquiv
  rw [a.normalizedWeil_card π m,fourier_normalized_laurent _ m hp _ h,he]

end
end GL3LLC.Fourier
