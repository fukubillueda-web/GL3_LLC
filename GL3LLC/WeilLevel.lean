import GL3LLC.InertialClass
import GL3LLC.NormalizedWeilOrbits

/-!
# Inertial classes at fixed rank and Swan conductor

At coprime rank and Swan conductor these are the unramified-twist
orbits. In rank three we compare with the quotient used in the
determinant normalization count.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open LocalWeil RankThree CategoryTheory

noncomputable section

structure WeilLevel (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n m : ℕ) where
  rep : FDRep ℂ (W F)
  sm : smooth F rep
  irr : LocalWeil.Irreducible F rep
  dim : Module.finrank ℂ rep = n
  sw : swan F rep = m

namespace WeilLevel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n m : ℕ}

instance setoid : Setoid (WeilLevel F n m) where
  r V R := InertiaIso F V.rep R.rep
  iseqv := ⟨fun _ => InertiaIso.refl _ _,fun h => h.symm,fun h k => h.trans k⟩

abbrev Orbits (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n m : ℕ) := Quotient (setoid (F := F) (n := n) (m := m))

def cls (V : WeilLevel F n m) : Orbits F n m := Quotient.mk _ V

theorem cls_eq (V R : WeilLevel F n m) :
    V.cls = R.cls ↔ InertiaIso F V.rep R.rep := Quotient.eq

theorem inertia (V : WeilLevel F n m) (hc : n.Coprime m) : irreducibleOnInertia F V.rep := by
  obtain ⟨ψ,_⟩ := CubicResidueData.exists_conductor_neg_one F
  exact irreducible_inertia F _ ψ V.sm V.irr (by rwa [V.dim,V.sw])

def cubic (V : WeilLevel F 3 m) : Weil F := ⟨V.rep,V.dim,V.sm,V.irr⟩

def orbit (V : WeilLevel F 3 m) : WeilTwistOrbits F m :=
  Quotient.mk _ ⟨V.cubic.cls,by
    obtain ⟨ψ,_⟩ := CubicResidueData.exists_conductor_neg_one F
    exact (V.cubic.swan_cls ψ).trans V.sw⟩

theorem orbit_eq (hp : ¬ 3 ∣ m) (V R : WeilLevel F 3 m) :
    V.orbit = R.orbit ↔ InertiaIso F V.rep R.rep := by
  have hc := Nat.prime_three.coprime_iff_not_dvd.mpr hp
  rw [orbit,orbit,Quotient.eq,InertiaIso.iff_twist F _ _ (V.inertia hc)]
  change V.cubic.cls.SameOrbit R.cubic.cls ↔ _
  simp only [WeilClass.SameOrbit,← Weil.cls_twist,Weil.cls_eq_iff]
  rfl

theorem orbit_surjective (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) :
    Function.Surjective (orbit (F := F) (m := m)) := by
  intro q
  obtain ⟨⟨r,h⟩,rfl⟩ := Quotient.exists_rep q
  obtain ⟨R,rfl⟩ := Quotient.exists_rep r
  obtain ⟨ψ,_⟩ := CubicResidueData.exists_conductor_neg_one F
  exact ⟨⟨R.rep,R.sm,R.irr,R.dim,(R.swan_cls ψ).symm.trans h⟩,rfl⟩

def orbitEquiv (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (hp : ¬ 3 ∣ m) :
    Orbits F 3 m ≃ WeilTwistOrbits F m :=
  Equiv.ofBijective (Quotient.lift orbit (fun V R h => (orbit_eq hp V R).mpr h)) (by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := Quotient.exists_rep a
      obtain ⟨y,rfl⟩ := Quotient.exists_rep b
      exact fun h => Quotient.sound ((orbit_eq hp x y).mp h)
    · intro q
      obtain ⟨V,hV⟩ := orbit_surjective F m q
      exact ⟨V.cls,hV⟩)

end WeilLevel

end
end GL3LLC.Fourier
