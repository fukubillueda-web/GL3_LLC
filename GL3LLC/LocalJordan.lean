import GL3LLC.LocalUnramTorus

/-!
# Level-one Jordan classes in rank three

Separate the Green character values from the orbit and centralizer
calculations. In particular we count both noncentral unipotent classes
over the actual residue field, including characteristics two and three.
-/

namespace GL3LLC.LocalUnram.Jordan

noncomputable section
open scoped Classical

variable {k : Type} [Field k]

abbrev GLk (k : Type) [Field k] := Matrix.GeneralLinearGroup (Fin 3) k

def block (c : k) : GLk k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,1,0; 0,1,c; 0,0,1]
    (by simp [Matrix.det_fin_three])

def J21 (p : k × k × k × kˣ × kˣ) : GLk k :=
  let (b,c,d,a,f) := p
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a:k),b,c; 0,(a:k),0; 0,d,(f:k)]
    (by simp [Matrix.det_fin_three])

def J3 (p : k × k × kˣ) : GLk k :=
  let (b,c,a) := p
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a:k),b,c; 0,(a:k),b; 0,0,(a:k)]
    (by simp [Matrix.det_fin_three])

def C (x : GLk k) := Subgroup.centralizer ({x} : Set (GLk k))

theorem comm_iff (x : GLk k) (e : k) :
    x ∈ C (block e) ↔
    x.val 1 0 = 0 ∧ x.val 2 0 = 0 ∧ x.val 0 0 = x.val 1 1 ∧
    x.val 1 2 = e*x.val 0 1 ∧ e*x.val 2 1 = 0 ∧ e*x.val 1 1 = e*x.val 2 2 := by
  rw [C,Subgroup.mem_centralizer_singleton_iff, ← Units.val_inj,Units.val_mul,Units.val_mul]
  change x.val * !![1,1,0; 0,1,e; 0,0,1] = !![1,1,0; 0,1,e; 0,0,1] * x.val ↔ _
  constructor
  · intro h
    have hh (i j : Fin 3) := congrArg (fun m : Matrix (Fin 3) (Fin 3) k => m i j) h
    have a := hh 0 0
    have b := hh 2 1
    have c := hh 0 1
    have d := hh 0 2
    have f := hh 2 2
    have g := hh 1 2
    simp [Matrix.mul_apply,Fin.sum_univ_succ,mul_comm] at a b c d f g
    rw [add_comm (x.val 0 1)] at c
    rw [add_comm (x.val 0 2)] at d
    exact ⟨a,b,add_right_cancel c,(add_right_cancel d).symm,mul_eq_zero.mpr f,add_right_cancel (g.trans (add_comm _ _))⟩
  · rintro ⟨a,b,c,d,f,g⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ,a,b,c,d,mul_comm _ e, f,g] <;> ring

def param21 (p : k × k × k × kˣ × kˣ) : C (block (0:k)) := by
  refine ⟨J21 p, (comm_iff _ _).mpr ?_⟩
  change (0:k) = 0 ∧ 0 = (0:k) ∧ (p.2.2.2.1:k) = p.2.2.2.1 ∧
    0 = (0:k)*p.1 ∧ 0*p.2.2.1 = 0 ∧ 0*(p.2.2.2.1:k) = 0*p.2.2.2.2
  simp

def param3 (p : k × k × kˣ) : C (block (1:k)) := by
  refine ⟨J3 p,(comm_iff _ _).mpr ?_⟩
  change (0:k) = 0 ∧ 0 = (0:k) ∧ (p.2.2:k) = p.2.2 ∧
    p.1 = (1:k)*p.1 ∧ 1*(0:k) = 0 ∧ 1*(p.2.2:k) = 1*p.2.2
  simp

theorem bij21 : Function.Bijective (param21 (k:=k)) := by
  constructor
  · rintro ⟨b,c,d,a,f⟩ ⟨b',c',d',a',f'⟩ h
    have e (i j : Fin 3) := congrArg (fun x : C (block (0:k)) => x.val.val i j) h
    exact Prod.ext (e 0 1) (Prod.ext (e 0 2) (Prod.ext (e 2 1)
      (Prod.ext (Units.ext (e 0 0)) (Units.ext (e 2 2)))))
  · rintro ⟨x,hx⟩
    obtain ⟨a,b,c,d,_,_⟩ := (comm_iff _ _).mp hx
    rw [zero_mul] at d
    have h := Matrix.GeneralLinearGroup.det_ne_zero x
    rw [Matrix.det_fin_three,a,b,c,d] at h
    simp only [mul_zero,zero_mul,add_zero,sub_zero,mul_ne_zero_iff] at h
    refine ⟨(x.val 0 1,x.val 0 2,x.val 2 1,Units.mk0 (x.val 1 1) h.1.1,
      Units.mk0 (x.val 2 2) h.2), Subtype.ext (Units.ext ?_)⟩
    change !![x.val 1 1,x.val 0 1,x.val 0 2;0,x.val 1 1,0;0,x.val 2 1,x.val 2 2] = x.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,c,d]

theorem bij3 : Function.Bijective (param3 (k:=k)) := by
  constructor
  · rintro ⟨b,c,a⟩ ⟨b',c',a'⟩ h
    have e (i j : Fin 3) := congrArg (fun x : C (block (1:k)) => x.val.val i j) h
    exact Prod.ext (e 0 1) (Prod.ext (e 0 2) (Units.ext (e 0 0)))
  · rintro ⟨x,hx⟩
    obtain ⟨a,b,c,d,f,g⟩ := (comm_iff _ _).mp hx
    simp only [one_mul] at d f g
    have h := Matrix.GeneralLinearGroup.det_ne_zero x
    rw [Matrix.det_fin_three,a,b,c,d,f,g] at h
    simp only [mul_zero,zero_mul,add_zero,sub_zero,mul_ne_zero_iff] at h
    refine ⟨(x.val 0 1,x.val 0 2,Units.mk0 (x.val 2 2) h.2),
      Subtype.ext (Units.ext ?_)⟩
    change !![x.val 2 2,x.val 0 1,x.val 0 2;0,x.val 2 2,x.val 0 1;0,0,x.val 2 2] = x.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,c,d,f,g]

/-- A scalar times a fixed unipotent block has the same centralizer. -/
def sz (a : kˣ) : GLk k := Units.map (Matrix.scalar (Fin 3)).toMonoidHom a

theorem sz_comm (a : kˣ) (x : GLk k) : x * sz a = sz a * x := by
  apply Units.ext
  exact (Matrix.scalar_commute (a:k) (fun _ => mul_comm _ _) x.val).symm

theorem sz_val (a : kˣ) (x : GLk k) : (sz a * x).val = (a:k) • x.val := by
  change Matrix.scalar _ (a:k) * x.val = _
  rw [Matrix.scalar_apply]
  ext i j
  simp [Matrix.diagonal_mul]

theorem conjugate_iff (x g h : GLk k) (a : kˣ) :
    g * (sz a * x) * g⁻¹ = h * (sz a * x) * h⁻¹ ↔
      (g : GLk k ⧸ C x) = (h : GLk k ⧸ C x) := by
  rw [QuotientGroup.eq, C, Subgroup.mem_centralizer_singleton_iff,
    ← mul_assoc g,sz_comm,← mul_assoc h,sz_comm,mul_assoc (sz a) g,mul_assoc (sz a) h,
    mul_assoc (sz a),mul_assoc (sz a),mul_left_cancel_iff]
  constructor
  · intro H
    calc
      _ = g⁻¹ * (h * x * h⁻¹) * h := by group
      _ = _ := by rw [← H]; group
  · intro H
    calc
      _ = g * (x * (g⁻¹*h)) * h⁻¹ := by group
      _ = _ := by rw [← H]; group

theorem jordan_not_irred (x : GLk k)
    (hx : x.val.mulVec ![1,0,0] = ![1,0,0]) (g : GLk k) (a : kˣ) :
    ¬irreducibleResidue k (g * (sz a * x) * g⁻¹).val := by
  intro hr
  have h := hr (g.val.mulVec ![1,0,0]) (a:k) (by
    rw [Units.val_mul,Units.val_mul,sz_val,Matrix.mulVec_mulVec,Matrix.mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one,Matrix.mul_one,
        ← Matrix.mulVec_mulVec,Matrix.smul_mulVec,hx,Matrix.mulVec_smul])
  have hh := (Matrix.mulVec_injective_iff_isUnit.mpr g.isUnit) (h.trans (Matrix.mulVec_zero _).symm)
  exact one_ne_zero (congrFun hh 0)

theorem fixed_block (e : k) : (block e).val.mulVec ![1,0,0] = ![1,0,0] := by
  change Matrix.mulVec !![1,1,0; 0,1,e; 0,0,1] ![1,0,0] = _
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

variable {G T : Type} [Group G] [Fintype G] [Fintype T]
  (e : G ≃* GLk k) (z : T → kˣ) (P : G → ℂ) (p : T → ℂ) (E : Finset G) (R : Finset T)
  (hE : ∀ g, g ∈ E ↔ irreducibleResidue k (e g).val)
  (hp : ∀ t ∈ Rᶜ, ∀ g, (e g).val.trace = 3 * (z t:k) → P g = p t)

def rep (x : GLk k) (u : GLk k ⧸ C x) : G := e.symm (Quotient.out u)
def el (x : GLk k) (t : T) : G := e.symm (sz (z t) * x)

def family (x : GLk k) (hx : x.val.mulVec ![1,0,0] = ![1,0,0]) (ht : x.val.trace = 3)
    (hE : ∀ g, g ∈ E ↔ irreducibleResidue k (e g).val)
    (hp : ∀ t ∈ Rᶜ, ∀ g, (e g).val.trace = 3 * (z t:k) → P g = p t) :
    Family P p Eᶜ Rᶜ where
  I := GLk k ⧸ C x
  fi := by
    letI : Fintype (GLk k) := Fintype.ofEquiv G e.toEquiv
    exact Fintype.ofFinite _
  rep := rep e x
  el := el e z x
  mem := by
    intro i t _
    rw [Finset.mem_compl,hE,map_mul,map_mul,map_inv,el,MulEquiv.apply_symm_apply]
    exact jordan_not_irred x hx _ _
  trace := by
    intro t h
    apply hp _ h
    rw [el,MulEquiv.apply_symm_apply,sz_val,Matrix.trace_smul,ht,smul_eq_mul,mul_comm]
  separates := by
    intro t _ i j h
    have he := congrArg e h
    simp only [rep,el,map_mul,map_inv,MulEquiv.apply_symm_apply] at he
    exact (QuotientGroup.out_eq' i).symm.trans
      (((conjugate_iff x _ _ _).mp he).trans (QuotientGroup.out_eq' j))

theorem contains_iff (x : GLk k) (hx : x.val.mulVec ![1,0,0] = ![1,0,0]) (ht : x.val.trace = 3)
    (t : T) (g : G) :
    (family e z P p E R x hx ht hE hp).contains t g ↔ IsConj (sz (z t) * x) (e g) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨Quotient.out i,?_⟩
    simp only [family,rep,el,map_mul,map_inv,MulEquiv.apply_symm_apply]
  · rintro ⟨a,ha⟩
    refine ⟨(a : GLk k ⧸ C x),e.injective ?_⟩
    simp only [family,rep,el,map_mul,map_inv,MulEquiv.apply_symm_apply]
    exact ((conjugate_iff x _ _ _).mpr (QuotientGroup.out_eq' _)).trans ha

theorem trace_block (c : k) : (block c).val.trace = 3 := by
  change Matrix.trace !![1,1,0; 0,1,c; 0,0,1] = (3:k)
  rw [Matrix.trace_fin_three]
  change (1:k)+1+1=3
  norm_num

theorem center_unique : C (1 : GLk k) = ⊤ := by
  ext x
  simp [C,Subgroup.mem_centralizer_singleton_iff]

def centralEquiv : (GLk k ⧸ C 1) ≃ Unit := by
  rw [center_unique]
  letI := QuotientGroup.subsingleton_quotient_top (G:=GLk k)
  exact ⟨fun _ => (),fun _ => ((1 : GLk k) : GLk k ⧸ (⊤ : Subgroup (GLk k))),fun _ => Subsingleton.elim _ _,fun _ => rfl⟩

/-- The Green value on a fixed scalar times one unipotent class.
The scalar is indexed by the base field, independently of the torus
chart or the choice of representatives of a centralizer. -/
def primary [Fintype kˣ] (ω : kˣ → ℂ) (x g : GLk k) : ℂ :=
  ∑ a : kˣ, if IsConj (sz a * x) g then ω a else 0

variable [Fintype kˣ] (θ : T → ℂ) (w : kˣ → T)
  (hw : ∀ a, w a ∈ Rᶜ) (hzw : ∀ a, z (w a) = a) (hwz : ∀ t ∈ Rᶜ, w (z t) = t)

include hw hzw hwz in
theorem family_value (x : GLk k) (hx : x.val.mulVec ![1,0,0] = ![1,0,0]) (ht : x.val.trace = 3)
    (g : G) :
    (family e z P p E R x hx ht hE hp).value θ g = primary (θ ∘ w) x (e g) := by
  unfold Family.value primary
  apply Finset.sum_bij' (fun t _ => z t) (fun a _ => w a)
  · exact fun _ _ => Finset.mem_univ _
  · exact fun a _ => hw a
  · exact hwz
  · exact fun a _ => hzw a
  · intro t h
    simp only [contains_iff,Function.comp_apply,hwz t h]

/-- The local content of Green's formula for the cuspidal orbit of
size three, off the regular elliptic locus. -/
def green (q : ℕ) (ω : kˣ → ℂ) (g : GLk k) : ℂ :=
  dimension q 1 * primary ω 1 g + (1-(q:ℂ)) * primary ω (block 0) g +
    primary ω (block 1) g

include hw hzw hwz hE hp in
theorem fieldTable (q : ℕ) (χ : G → ℂ) (D : RegularTable P χ p θ E R)
    (h : ∀ g ∉ E, χ g = green q (θ ∘ w) (e g)) :
    Nonempty (FieldTable k q P χ p θ E R) := by
  have h1 : (1 : GLk k).val.mulVec ![1,0,0] = ![1,0,0] := by simp
  have h3 : (1 : GLk k).val.trace = 3 := by simp
  let U := family e z P p E R 1 h1 h3 hE hp
  let V := family e z P p E R (block 0) (fixed_block _) (trace_block _) hE hp
  let W := family e z P p E R (block 1) (fixed_block _) (trace_block _) hE hp
  refine ⟨⟨D,U,V,W,centralEquiv,?_,?_,?_⟩⟩
  · exact e.toEquiv.trans ((Subgroup.groupEquivQuotientProdSubgroup (s:=C (block 0))).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ bij21).symm))
  · exact e.toEquiv.trans ((Subgroup.groupEquivQuotientProdSubgroup (s:=C (block 1))).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ bij3).symm))
  · intro g hg
    dsimp only [U,V,W]
    rw [h g hg, green]
    simp only [family_value e z P p E R hE hp θ w hw hzw hwz]

end
end GL3LLC.LocalUnram.Jordan
