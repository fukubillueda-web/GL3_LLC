import GL3LLC.IwahoriGraded
import GL3LLC.IwahoriQuotient
import GL3LLC.ResidualCharThree
import GL3LLC.CubicResidueData

/-!
# The regular characters of the last Iwahori quotient

The uniformizer gives the coordinates. An arbitrary nontrivial
residue character gives the dual coordinates. Regularity requires
all three dual coordinates to be units, a condition independent
of the choice of the nontrivial character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits IwahoriDigits
  CubicResidueData ResidualCharThree

noncomputable section

section Coordinates

variable {k : Type} [Field k] (θ : FiniteAddChar k)

def linearChar (a : Fin 3 → k) : Multiplicative (Fin 3 → k) →* ℂˣ :=
  MonoidHom.mk' (fun x => finiteAddCharToUnits θ (a ⬝ᵥ x.toAdd)) (by
    intro x y
    rw [toAdd_mul,dotProduct_add,AddChar.map_add_eq_mul])

theorem linearChar_injective (ht : θ ≠ 1) : Function.Injective (linearChar θ) := by
  intro a b h
  funext i
  by_contra he
  obtain ⟨y,hy⟩ := AddChar.ne_one_iff.mp ht
  let t := y / (a i - b i)
  have hh := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i t))
  have hv : finiteAddCharToUnits θ (a i * t) = finiteAddCharToUnits θ (b i * t) := by
    simpa only [linearChar,MonoidHom.mk'_apply,toAdd_ofAdd,dotProduct_single] using hh
  have hm : finiteAddCharToUnits θ y = 1 := by
    calc
      _ = finiteAddCharToUnits θ (a i * t - b i * t) := by
        rw [← sub_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr he)]
      _ = 1 := by rw [AddChar.map_sub_eq_div,hv,div_self']
  exact hy (congrArg Units.val hm)

theorem linearChar_change [Fintype k] (ht : θ ≠ 1) (θ' : FiniteAddChar k) (ht' : θ' ≠ 1) :
    ∃ c : kˣ, ∀ a : Fin 3 → k, linearChar θ' a = linearChar θ (fun i => (c:k) * a i) := by
  let c := finiteAddCharCoefficient θ ht θ'
  have hc : c ≠ 0 := by
    intro h
    apply ht'
    ext z
    rw [← finiteAddCharCoefficient_apply θ ht θ' z]
    change θ (c*z) = 1
    rw [h,zero_mul,AddChar.map_zero_eq_one]
  refine ⟨Units.mk0 c hc,fun a => ?_⟩
  apply MonoidHom.ext
  intro x
  apply Units.ext
  change θ' (a ⬝ᵥ x.toAdd) = θ ((fun i => c * a i) ⬝ᵥ x.toAdd)
  simpa only [dotProduct,Finset.mul_sum,mul_assoc] using
    (finiteAddCharCoefficient_apply θ ht θ' (a ⬝ᵥ x.toAdd)).symm

end Coordinates

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π : F) = 1)
  (r : ℤ) (hr : 0 < r) (m : ℕ) (hm : 0 < m) (θ : FiniteAddChar (ResidueField F))

abbrev Coeff (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := Fin 3 → (ResidueField F)ˣ

def gradedChar (a : Coeff F) : U F r hr →* ℂˣ :=
  (linearChar θ (fun i => a i)).comp (digitHom π hπ r hr)

theorem gradedChar_apply (a : Coeff F) (x : U F r hr) :
    (gradedChar π hπ r hr θ a x : ℂ) =
      θ ((fun i => (a i : ResidueField F)) ⬝ᵥ (digitHom π hπ r hr x).toAdd) := rfl

theorem gradedChar_injective (ht : θ ≠ 1) :
    Function.Injective (gradedChar π hπ r hr θ) := by
  intro a b he
  have hh : (fun i => (a i : ResidueField F)) = (fun i => (b i : ResidueField F)) := by
    apply linearChar_injective θ ht
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := digitHom_surjective π hπ r hr x
    exact DFunLike.congr_fun he y
  exact funext fun i => Units.ext (congrFun hh i)

theorem gradedChar_trivial (a : Coeff F) (x : U F r hr)
    (hx : x.val ∈ U F (r+1) (add_pos hr zero_lt_one)) : gradedChar π hπ r hr θ a x = 1 := by
  have he : digitHom π hπ r hr x = 1 := by
    rw [← MonoidHom.mem_ker,digitHom_ker]
    exact hx
  rw [gradedChar,MonoidHom.comp_apply,he,map_one]

def barDigit : Hbar π m hm ≃* Multiplicative (Fin 3 → ResidueField F) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (projectU_surjective π m hm)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq
      ((projectU_ker π m hm hπ).trans (digitHom_ker π hπ (m:ℤ) _).symm)).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ (digitHom_surjective π hπ (m:ℤ) (by exact_mod_cast hm))))

theorem barDigit_apply (x : U F (m:ℤ) (by exact_mod_cast hm)) :
    barDigit π hπ m hm (projectU π m hm x) = digitHom π hπ (m:ℤ) (by exact_mod_cast hm) x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective _ (projectU_surjective π m hm)
  have he : e (QuotientGroup.mk x) = projectU π m hm x := rfl
  rw [← he,barDigit,MulEquiv.trans_apply]
  simp only [e,MulEquiv.symm_apply_apply]
  rfl

def barChar (a : Coeff F) : Hbar π m hm →* ℂˣ :=
  (linearChar θ (fun i => a i)).comp (barDigit π hπ m hm).toMonoidHom

theorem barChar_apply (a : Coeff F) (x : U F (m:ℤ) (by exact_mod_cast hm)) :
    barChar π hπ m hm θ a (projectU π m hm x) = gradedChar π hπ (m:ℤ) (by exact_mod_cast hm) θ a x := by
  rw [barChar,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,barDigit_apply]
  rfl

theorem barChar_injective (ht : θ ≠ 1) : Function.Injective (barChar π hπ m hm θ) := by
  intro a b he
  apply gradedChar_injective π hπ (m:ℤ) (by exact_mod_cast hm) θ ht
  ext x
  rw [← barChar_apply,← barChar_apply,he]

def regularChars : Set (Hbar π m hm →* ℂˣ) := Set.range (barChar π hπ m hm θ)

theorem card_regularChars (ht : θ ≠ 1) :
    Nat.card (regularChars π hπ m hm θ) = (residueCard F - 1)^3 := by
  letI := residueFieldFintype F
  rw [regularChars,Nat.card_range_of_injective (barChar_injective π hπ m hm θ ht),
    Nat.card_fun,Nat.card_fin,Nat.card_units,Nat.card_eq_fintype_card]
  rfl

theorem regularChars_mono (ht : θ ≠ 1) (θ' : FiniteAddChar (ResidueField F)) (ht' : θ' ≠ 1) :
    regularChars π hπ m hm θ' ⊆ regularChars π hπ m hm θ := by
  letI := residueFieldFintype F
  obtain ⟨c,hc⟩ := linearChar_change θ ht θ' ht'
  rintro _ ⟨a,rfl⟩
  refine ⟨fun i => c * a i,?_⟩
  rw [barChar,barChar,hc]
  rfl

theorem regularChars_eq (ht : θ ≠ 1) (θ' : FiniteAddChar (ResidueField F)) (ht' : θ' ≠ 1) :
    regularChars π hπ m hm θ' = regularChars π hπ m hm θ :=
  Set.Subset.antisymm (regularChars_mono π hπ m hm θ ht θ' ht')
    (regularChars_mono π hπ m hm θ' ht' θ ht)

end
end GL3LLC.IwahoriNormalizer
