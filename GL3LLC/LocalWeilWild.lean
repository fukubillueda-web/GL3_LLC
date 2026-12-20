import GL3LLC.LocalWeilUnramified
import GL3LLC.CubicWeilComparison

/-!
# Wild irreducibility

Passing to the image of inertia gives a finite group with cyclic tame
quotient. The order of this quotient is prime to the rank when the rank
is a power of the residue characteristic. This proves the wild assertion
in lem:general-inertia. Its cubic application applies to both ranges of
the separable comparison.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open FiniteGaloisRepresentations CyclicRestriction MonomialInduction

noncomputable section

namespace LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem tame_generator (N : Subgroup (inertia F)) [N.Normal]
    (ho : openInertia F N) (hw : wildInertia F ≤ N) :
    ∃ t : inertia F, ∃ r : ℕ, r.Coprime (residueCharacteristic F) ∧ t ^ r ∈ N ∧
      ∀ g : inertia F, ∃ z : ℤ, ∃ n ∈ N, g = t ^ z * n := by
  obtain ⟨hf, hc, hr⟩ := tame_quotient F N ho hw
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := inertia F ⧸ N)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨t, Nat.card (inertia F ⧸ N), hr, ?_, ?_⟩
  · apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  · intro g
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hx (QuotientGroup.mk g))
    refine ⟨z, (t ^ z)⁻¹ * g, QuotientGroup.eq.mp ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [QuotientGroup.mk_zpow]
    exact hz

variable (V : FDRep ℂ (W F))

def irreducibleOnWildInertia : Prop :=
  (∀ U : Submodule ℂ V,
    (∀ g ∈ wildInertia F, ∀ v ∈ U, V.ρ g.val v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    0 < Module.finrank ℂ V

theorem irreducible_wild_of_inertia (hV : smooth F V)
    (hi : irreducibleOnInertia F V) (a : ℕ)
    (hd : Module.finrank ℂ V = residueCharacteristic F ^ a) :
    irreducibleOnWildInertia F V := by
  let T := resRep (inertia F).subtype V
  have hfin : Set.Finite (Set.range T.ρ) := by
    apply (finite_inertia_image F V hV).subset
    rintro _ ⟨g, rfl⟩
    exact ⟨g.val, g.property, rfl⟩
  have hirr : ∀ U : Submodule ℂ T, (∀ g v, v ∈ U → T.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    exact hi.1 U (fun g hg v hv => hU ⟨g, hg⟩ v hv)
  refine ⟨irreducible_of_coprime_quotients T (wildInertia F) hfin hirr ?_, hi.2⟩
  intro N hN hw hker
  have ho : openInertia F N := by
    obtain ⟨S, hS⟩ := hV
    exact ⟨S, fun g hg => hker g (hS _ hg)⟩
  obtain ⟨t, r, hcop, ht, hgen⟩ := tame_generator F N ho hw
  have hdim : Module.finrank ℂ T = residueCharacteristic F ^ a := hd
  refine ⟨t, r, ?_, ht, hgen⟩
  rw [hdim]
  exact hcop.pow_right a

theorem irreducible_wild (ψ : LocalAddCharData F) (hV : smooth F V)
    (hi : Irreducible F V) (hcop : (Module.finrank ℂ V).Coprime (swan F V))
    (a : ℕ) (hd : Module.finrank ℂ V = residueCharacteristic F ^ a) :
    irreducibleOnWildInertia F V :=
  irreducible_wild_of_inertia F V hV (irreducible_inertia F V ψ hV hi hcop) a hd

theorem irreducible_wild_twist (h : irreducibleOnWildInertia F V) (φ : W F →* ℂˣ) :
    irreducibleOnWildInertia F (twist V φ) := by
  refine ⟨fun U hU => h.1 U ?_, h.2⟩
  intro g hg v hv
  have h' : (φ g.val : ℂ) • V.ρ g.val v ∈ U := hU g hg v hv
  have he := inv_smul_smul₀ (φ g.val).ne_zero (V.ρ g.val v)
  exact (congrArg (fun z : V => z ∈ U) he).mp (U.smul_mem (φ g.val : ℂ)⁻¹ h')

end LocalWeil

namespace CubicWeil

open LocalWeil

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace E] [Algebra F E]

/-- Both the deep and the corrected strict representation are irreducible
on wild inertia, even after an arbitrary twist. The argument uses the
untwisted Swan exponent, which is prime to three. -/
theorem WeilFormulas.wild (m : ℕ) (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (xi : ContinuousQuasiChar E) (beta : E) (a : ResidueField F) (V : FDRep ℂ (W F))
    (h : WeilFormulas F E m psi hpsi xi beta a V)
    (hchar : residueCharacteristic F = 3) (hprime : ¬ 3 ∣ m) :
    irreducibleOnWildInertia F V ∧ ∀ φ : W F →* ℂˣ,
      irreducibleOnWildInertia F (twist V φ) := by
  obtain ⟨hd, hs, hi, _, _, hm, _⟩ := h
  have hcop : (Module.finrank ℂ V).Coprime (swan F V) := by
    rw [hd, hm]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hprime
  have hW := irreducible_wild F V psi hs hi hcop 1 (by rw [hd, hchar, pow_one])
  exact ⟨hW, irreducible_wild_twist F V hW⟩

end CubicWeil
end
end GL3LLC
