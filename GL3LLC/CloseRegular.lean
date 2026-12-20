import GL3LLC.CloseKbar
import GL3LLC.IwahoriBijection

/-!
# Regular types over two close fields

Pass to the last layer of the normalizer quotient. The dual map
identifies each character with the character of the transported
coefficient triple. The regular irreducible classes are therefore
matched by the actual group isomorphism, independently of the
auxiliary residue characters.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet Section17IwahoriPowers IwahoriNormalizer IwahoriUnits
noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} {C : Proximity F L n}

open FiniteIrreducible RankThree

variable (C) (m : ℕ) (hlim : m < 3*n) (hm : 0 < m)
  (θ : FiniteAddChar (ResidueField F)) (θ' : FiniteAddChar (ResidueField L))

theorem last_lift (x : U F (m:ℤ) (by exact_mod_cast hm)) :
    ∃ y : U L (m:ℤ) (by exact_mod_cast hm), C.Layer 0 x.val.val y.val.val ∧
      C.lastEquiv m hlim hm (projectU C.leftUnit m hm x) = projectU C.rightUnit m hm y := by
  let g : K F := ⟨x.val,U_le_K F _ _ x.property⟩
  obtain ⟨k,hk⟩ := Paired.total C (by omega) g
  let y : U L (m:ℤ) (by exact_mod_cast hm) :=
    ⟨k.val,(hk.mem_U_iff (m:ℤ) (by omega) (by omega)).mp x.property⟩
  have h : C.Layer 0 x.val.val y.val.val := hk.layer (U_le_I F _ _ x.property)
  exact ⟨y,h,C.lastEquiv_apply m hlim hm x y h⟩

theorem barChar_transport (hn : 0 < n)
    (hθ : ∀ z, θ' (C.residueEquiv hn z) = θ z) (a : Coeff F) :
    (barChar C.rightUnit C.ord_rightUnit m hm θ'
      (fun i => Units.map (C.residueEquiv hn).toMonoidHom (a i))).comp
      (C.lastEquiv m hlim hm).toMonoidHom = barChar C.leftUnit C.ord_leftUnit m hm θ a := by
  apply MonoidHom.ext; intro u
  obtain ⟨x,rfl⟩ := projectU_surjective C.leftUnit m hm u
  obtain ⟨y,hxy,he⟩ := C.last_lift m hlim hm x
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,he,barChar_apply,barChar_apply]
  exact (C.gradedChar_transport hn m hm hlim x y hxy θ θ' hθ a).symm

theorem related_regular (hn : 0 < n)
    (hθ : ∀ z, θ' (C.residueEquiv hn z) = θ z) (χ : Hbar C.rightUnit m hm →* ℂˣ) :
    χ ∈ regularChars C.rightUnit C.ord_rightUnit m hm θ' ↔
      χ.comp (C.lastEquiv m hlim hm).toMonoidHom ∈
        regularChars C.leftUnit C.ord_leftUnit m hm θ := by
  constructor
  · rintro ⟨b,rfl⟩
    let a : Coeff F := fun i => Units.map (C.residueEquiv hn).symm.toMonoidHom (b i)
    have ha : (fun i => Units.map (C.residueEquiv hn).toMonoidHom (a i)) = b := by
      funext i; apply Units.ext
      exact (C.residueEquiv hn).apply_symm_apply (b i)
    exact ⟨a,by rw [← ha,C.barChar_transport m hlim hm θ θ' hn hθ]⟩
  · rintro ⟨a,ha⟩
    refine ⟨fun i => Units.map (C.residueEquiv hn).toMonoidHom (a i),?_⟩
    rw [← C.barChar_transport m hlim hm θ θ' hn hθ] at ha
    apply MonoidHom.ext; intro x
    obtain ⟨y,rfl⟩ := (C.lastEquiv m hlim hm).surjective x
    exact DFunLike.congr_fun ha y

variable (ht : θ ≠ 1) (ht' : θ' ≠ 1)

include ht ht' in
theorem regular_iff (χ : Hbar C.rightUnit m hm →* ℂˣ) :
    χ ∈ regularChars C.rightUnit C.ord_rightUnit m hm θ' ↔
      χ.comp (C.lastEquiv m hlim hm).toMonoidHom ∈
        regularChars C.leftUnit C.ord_leftUnit m hm θ := by
  have hn : 0 < n := by omega
  let τ := θ.compAddMonoidHom (C.residueEquiv hn).symm.toAddMonoidHom
  have hτ (z) : τ (C.residueEquiv hn z) = θ z :=
    congrArg θ ((C.residueEquiv hn).symm_apply_apply z)
  have hne : τ ≠ 1 := by
    obtain ⟨z,hz⟩ := AddChar.ne_one_iff.mp ht
    exact AddChar.ne_one_iff.mpr ⟨_,(hτ z).trans_ne hz⟩
  rw [regularChars_eq _ _ m hm τ hne θ' ht']
  exact C.related_regular m hlim hm θ τ hn hτ χ

def regularClassEquiv :
    RegularClass C.leftUnit C.ord_leftUnit m hm θ ≃
      RegularClass C.rightUnit C.ord_rightUnit m hm θ' :=
  FiniteIrreducible.regularEquiv (C.barEquiv m hlim) _ _ (C.lastEquiv m hlim hm)
    (fun _ => rfl) _ _ (C.regular_iff m hlim hm θ θ' ht ht')

theorem regularClassEquiv_cls (c : RegularClass C.leftUnit C.ord_leftUnit m hm θ)
    (A : Irrep (Kbar C.leftUnit m)) (ha : A.cls = c.val) :
    (C.regularClassEquiv m hlim hm θ θ' ht ht' c).val = (push (C.barEquiv m hlim) A).cls := by
  change classEquiv (C.barEquiv m hlim) c.val = _
  rw [← ha,classEquiv_cls]

variable [CharP (ResidueField F) 3] [CharP (ResidueField L) 3] (hp : ¬ 3 ∣ m)

def normalizedInductionEquiv :
    NormalizedAuto C.leftUnit m ≃ NormalizedAuto C.rightUnit m :=
  (IwahoriNormalizer.regularEquiv C.leftUnit C.ord_leftUnit m hm hp θ ht).symm.trans
    ((C.regularClassEquiv m hlim hm θ θ' ht ht').trans
      (IwahoriNormalizer.regularEquiv C.rightUnit C.ord_rightUnit m hm hp θ' ht'))

end
end GL3LLC.CloseFields.Proximity
