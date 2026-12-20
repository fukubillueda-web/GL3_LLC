import GL3LLC.LocalGJCompact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Compact induction through a finite quotient
Evaluate at the identity of the inner group. Recover by lifting each
element of the quotient and dividing out the scalar character.
-/
namespace GL3LLC.LocalUnram.Compact
noncomputable section
open scoped Classical
variable {G Q W U : Type} [Group G] [Group Q]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {B : Subgroup G} {H : Subgroup Q} (p : B →* Q) (χ : B →* ℂˣ)

def pull (S : Representation ℂ Q W) : Representation ℂ B W where
  toFun b := (χ b:ℂ) • S (p b)
  map_one' := by rw [map_one,map_one,map_one,Units.val_one,one_smul]
  map_mul' := by
    intro b c
    rw [map_mul,map_mul,map_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

def pre (p : B →* Q) (H : Subgroup Q) : Subgroup G := (H.comap p).map B.subtype

def toB : pre p H →* B :=
  (pre p H).subtype.codRestrict B (by
    rintro ⟨_,b,_,rfl⟩
    exact b.property)

def toH : pre p H →* H :=
  (p.comp (toB p)).codRestrict H (by
    rintro ⟨_,b,hb,rfl⟩
    exact hb)

def up (b : B) (h : p b ∈ H) : pre p H := ⟨b.val,b,h,rfl⟩

variable (S : Representation ℂ H W)

def small : Representation ℂ (pre p H) W :=
  pull (toH p) (χ.comp (toB p)) S

local notation "big" => pull p χ (rep S)
local notation "low" => small p χ S

def flatten [Finite Q] : space big →ₗ[ℂ] space low where
  toFun f := ⟨fun x => ev S (f.val x),by
    constructor
    · intro a x
      dsimp only
      rw [show a.val = (toB p a).val from rfl, f.property.1]
      change ev S ((χ (toB p a):ℂ) • rep S (toH p a).val (f.val x)) = _
      rw [map_smul,ev_equivariant]
      rfl
    · obtain ⟨T,hT⟩ := f.property.2
      let y := fun q : Q => Function.invFun p q
      letI := Fintype.ofFinite Q
      refine ⟨Finset.univ.biUnion (fun q : Q => T.image (fun t => (y q).val * t)),?_⟩
      intro x hx
      obtain ⟨b,t,ht,rfl⟩ := hT x (fun e => hx (by simp [e]))
      have hy : p (y (p b)) = p b := Function.invFun_eq ⟨b,rfl⟩
      have hu : p (b * (y (p b))⁻¹) ∈ H := by
        rw [map_mul,map_inv,hy,mul_inv_cancel]
        exact H.one_mem
      refine ⟨up p _ hu,_,Finset.mem_biUnion.mpr
        ⟨p b,Finset.mem_univ _,Finset.mem_image.mpr ⟨t,ht,rfl⟩⟩,?_⟩
      change b.val * t = b.val * (y (p b)).val⁻¹ * ((y (p b)).val * t)
      rw [mul_assoc,inv_mul_cancel_left]⟩
  map_add' := by intro x y; apply Subtype.ext; funext; rfl
  map_smul' := by intro c x; apply Subtype.ext; funext; rfl

theorem flatten_apply [Finite Q] (f : space big) (b : B) (x : G) :
    (flatten p χ S f).val (b.val*x) = (χ b:ℂ) • (f.val x).val (p b) := by
  change ev S (f.val (b.val*x)) = _
  rw [f.property.1]
  change ev S ((χ b:ℂ) • rep S (p b) (f.val x)) = _
  rw [map_smul,ev_translate]

variable (hp : Function.Surjective p)

include hp in
theorem flatten_injective [Finite Q] : Function.Injective (flatten p χ S) := by
  intro f g h
  apply Subtype.ext
  funext x
  apply Subtype.ext
  funext q
  obtain ⟨b,rfl⟩ := hp q
  apply (smul_right_injective W (χ b).ne_zero)
  dsimp only
  rw [← flatten_apply p χ S f,← flatten_apply p χ S g,h]

def recover (f : space low) (x : G) (q : Q) : W :=
  (χ (Function.invFun p q):ℂ)⁻¹ • f.val ((Function.invFun p q).val * x)

theorem recover_apply (f : space low) (x : G) (b : B) :
    recover p χ S f x (p b) = (χ b:ℂ)⁻¹ • f.val (b.val * x) := by
  let c := Function.invFun p (p b)
  have hc : p c = p b := Function.invFun_eq ⟨b,rfl⟩
  have hu : p (c*b⁻¹) ∈ H := by rw [map_mul,map_inv,hc,mul_inv_cancel]; exact H.one_mem
  let a := up p _ hu
  have ha : toH p a = 1 := by
    apply Subtype.ext
    change p (c*b⁻¹) = 1
    rw [map_mul,map_inv,hc,mul_inv_cancel]
  have he := f.property.1 a (b.val*x)
  change f.val (c.val*b.val⁻¹*(b.val*x)) =
    (χ (c*b⁻¹):ℂ) • S (toH p a) (f.val (b.val*x)) at he
  rw [mul_assoc,inv_mul_cancel_left,ha,map_one,Module.End.one_apply,
    map_mul,map_inv,Units.val_mul,Units.val_inv_eq_inv_val,mul_smul] at he
  change (χ c:ℂ)⁻¹ • f.val (c.val*x) = _
  rw [he,inv_smul_smul₀ (χ c).ne_zero]

include hp in
theorem recover_mem [Finite Q] (f : space low) (x : G) :
    recover p χ S f x ∈ space S := by
  letI := Fintype.ofFinite Q
  refine ⟨?_,Finset.univ,fun q _ => ⟨1,q,Finset.mem_univ _,(one_mul q).symm⟩⟩
  intro h q
  obtain ⟨b,hb⟩ := hp h.val
  obtain ⟨c,rfl⟩ := hp q
  let a := up p b (show p b ∈ H by rw [hb]; exact h.property)
  have ha : toH p a = h := Subtype.ext hb
  rw [← hb,← map_mul,recover_apply,recover_apply]
  have he := f.property.1 a (c.val * x)
  change f.val (b.val*(c.val*x)) = (χ b:ℂ) • S (toH p a) (f.val (c.val*x)) at he
  rw [ha] at he
  rw [Subgroup.coe_mul,mul_assoc,he,map_mul,Units.val_mul,mul_inv_rev,
    mul_smul,inv_smul_smul₀ (χ b).ne_zero,map_smul]

include hp in
theorem flatten_surjective [Finite Q] : Function.Surjective (flatten p χ S) := by
  intro f
  let v := fun x => (⟨recover p χ S f x,recover_mem p χ S hp f x⟩ : space S)
  have hv : v ∈ space big := by
    constructor
    · intro b x
      apply Subtype.ext
      funext q
      obtain ⟨c,rfl⟩ := hp q
      change recover p χ S f (b.val*x) (p c) = (χ b:ℂ) • recover p χ S f x (p c * p b)
      rw [← map_mul,recover_apply,recover_apply,Subgroup.coe_mul,mul_assoc,map_mul,
        Units.val_mul,mul_inv_rev,mul_smul,smul_inv_smul₀ (χ b).ne_zero]
    · obtain ⟨T,hT⟩ := f.property.2
      refine ⟨T,?_⟩
      intro x hx
      have hn : ∃ b : B, f.val (b.val*x) ≠ 0 := by
        by_contra! ht
        apply hx
        apply Subtype.ext
        funext q
        obtain ⟨b,rfl⟩ := hp q
        change recover p χ S f x (p b) = 0
        rw [recover_apply,ht,smul_zero]
      obtain ⟨b,hb⟩ := hn
      obtain ⟨a,t,ht,ha⟩ := hT _ hb
      refine ⟨b⁻¹ * toB p a,t,ht,?_⟩
      change x = b.val⁻¹ * a.val * t
      rw [mul_assoc,← ha,inv_mul_cancel_left]
  refine ⟨⟨v,hv⟩,?_⟩
  apply Subtype.ext
  funext x
  change recover p χ S f x 1 = f.val x
  simpa using recover_apply p χ S f x 1

def transitive [Finite Q] (hp : Function.Surjective p) :
    Representation.Equiv (rep big) (rep low) :=
  Representation.Equiv.mk (LinearEquiv.ofBijective (flatten p χ S)
    ⟨flatten_injective p χ S hp,flatten_surjective p χ S hp⟩) (fun _ => LinearMap.ext fun _ => rfl)

section
variable {A : Representation ℂ B W} {C : Representation ℂ B U}

def onFunctions (e : Representation.Equiv A C) : space A →ₗ[ℂ] space C where
  toFun f := ⟨fun g => e.toLinearEquiv (f.val g),by
    obtain ⟨T,hT⟩ := f.property.2
    refine ⟨?_,T,?_⟩
    · intro h g
      dsimp only
      rw [f.property.1]
      exact Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap _ _
    · intro g hg
      exact hT g (fun h => hg (by simp [h]))⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    funext x
    exact map_add e.toLinearEquiv (f.val x) (g.val x)
  map_smul' := by
    intro a f
    apply Subtype.ext
    funext x
    exact map_smul e.toLinearEquiv a (f.val x)

def repCongr (e : Representation.Equiv A C) : Representation.Equiv (rep A) (rep C) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinear (onFunctions e) (onFunctions e.symm)
      (LinearMap.ext fun f => Subtype.ext (funext fun x =>
        e.toLinearEquiv.apply_symm_apply (f.val x)))
      (LinearMap.ext fun f => Subtype.ext (funext fun x =>
        e.toLinearEquiv.symm_apply_apply (f.val x))))
    (fun _ => LinearMap.ext fun _ => rfl)
end

def pullCongr {A : Representation ℂ Q W} {C : Representation ℂ Q U}
    (e : Representation.Equiv A C) :
    Representation.Equiv (pull p χ A) (pull p χ C) :=
  Representation.Equiv.mk e.toLinearEquiv (by
    intro b
    apply LinearMap.ext
    intro v
    change e.toLinearEquiv ((χ b:ℂ) • A (p b) v) =
      (χ b:ℂ) • C (p b) (e.toLinearEquiv v)
    rw [map_smul]
    exact congrArg ((χ b:ℂ) • ·)
      (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (p b) v))

def bidual (V : FDRep ℂ Q) :
    Representation.Equiv V.ρ (Representation.dual (Representation.dual V.ρ)) :=
  Representation.Equiv.mk (Module.evalEquiv ℂ V) (by
    intro g
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro l
    change l (V.ρ g v) = l (V.ρ (g⁻¹)⁻¹ v)
    rw [inv_inv])

end
end GL3LLC.LocalUnram.Compact
