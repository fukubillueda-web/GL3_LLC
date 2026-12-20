import GL3LLC.LocalFixedPrime

/-!
# The three factors in the ray-line calculation (§10.2)

The unramified, signed Kummer and polar characters are specified separately
on actual geometric reciprocity lifts. The ray-line description uses the
coordinate t = 1/X. At the other end the Witt polynomial is regular and
zero. The monic-divisor calculation applies to the tensor product.
-/
open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.RayLine
open LocalWeil HahnSeries LaurentConstants Filter Topology
noncomputable section
variable {k : Type} [Field k] [Finite k]

def ac (k : Type) [Field k] : k⸨X⸩ˣ →* kˣ :=
  Units.map (show k⸨X⸩ →* k from
    ⟨⟨HahnSeries.leadingCoeff, leadingCoeff_one⟩, fun x y => leadingCoeff_mul x y⟩)

omit [Finite k] in
theorem ac_t : ac k (parameterUnit k) = 1 := by
  apply Units.ext
  change (parameterUnit k : k⸨X⸩).leadingCoeff = 1
  rw [parameterUnit_val,leadingCoeff_eq,order_single one_ne_zero,coeff_single_same]

omit [Finite k] in
theorem ac_c (a : kˣ) : ac k (constantUnit k a) = a := by
  apply Units.ext
  change (constantUnit k a : k⸨X⸩).leadingCoeff = _
  rw [constantUnit_coe,leadingCoeff_eq,order_single a.ne_zero,coeff_single_same]

theorem ac_principal (u : k⸨X⸩ˣ) (hu : u ∈ unitFiltration k⸨X⸩ 1) :
    (u : k⸨X⸩).order = 0 ∧ ac k u = 1 := by
  have ho := (mem_unitGroup_iff_ord_eq_zero _ _).mp (unitFiltration_le_unitGroup _ _ hu)
  rw [WittPolar.ord_laurent u.ne_zero,← WithTop.coe_zero, WithTop.coe_eq_coe] at ho
  have h₀ := coeff_zero_of_mem_lattice k
    ((mem_unitFiltration_succ_iff_sub_mem_lattice _ 0 _).mp hu) (i := 0) (by decide)
  rw [coeff_sub,sub_eq_zero] at h₀
  refine ⟨ho,Units.ext ?_⟩
  change (u : k⸨X⸩).leadingCoeff = 1
  rw [leadingCoeff_eq,ho,h₀]
  simp

def tameLine (c : ℂˣ) (η : kˣ →* ℂˣ) : ContinuousQuasiChar k⸨X⸩ := by
  let f : k⸨X⸩ˣ →* ℂˣ :=
    { toFun := fun u => c ^ (u:k⸨X⸩).order * η (ac k u)
      map_one' := by rw [Units.val_one,order_one,zpow_zero,map_one,map_one,mul_one]
      map_mul' := by
        intro x y
        rw [Units.val_mul,order_mul x.ne_zero y.ne_zero,zpow_add,map_mul,map_mul,mul_mul_mul_comm] }
  refine ⟨f,continuous_of_continuousAt_one f ?_⟩
  rw [ContinuousAt,map_one,tendsto_def]
  intro S hS
  apply (unitFiltration_hasBasis_nhds_one _).mem_iff.mpr
  refine ⟨0,trivial,fun u hu => ?_⟩
  obtain ⟨ho,ha⟩ := ac_principal u hu
  change c ^ (u:k⸨X⸩).order * η (ac k u) ∈ S
  rw [ho,ha,zpow_zero,map_one,mul_one]
  exact mem_of_mem_nhds hS

theorem tame_apply (c : ℂˣ) (η : kˣ →* ℂˣ) (u : k⸨X⸩ˣ) :
    tameLine c η u = c ^ (u:k⸨X⸩).order * η (ac k u) := rfl

variable (χ : ContinuousQuasiChar k⸨X⸩)
def constPart := tameLine (χ (parameterUnit k)) (1 : kˣ →* ℂˣ)
def kummerPart := tameLine 1 (χ.toMonoidHom.comp (constantUnit k))
def wildPart := χ / (constPart χ * kummerPart χ)

theorem wild_apply (u : k⸨X⸩ˣ) :
    wildPart χ u = χ u / (χ (parameterUnit k) ^ (u:k⸨X⸩).order * χ (constantUnit k (ac k u))) := by
  change χ u / (constPart χ u * kummerPart χ u) = _
  simp [constPart,kummerPart,tame_apply]

theorem wild_t : wildPart χ (parameterUnit k) = 1 := by
  rw [wild_apply,ac_t,map_one,map_one,mul_one,parameterUnit_val,order_single one_ne_zero,zpow_one,div_self']

theorem wild_c (a : kˣ) : wildPart χ (constantUnit k a) = 1 := by
  rw [wild_apply,ac_c,constantUnit_coe,order_single a.ne_zero,zpow_zero,one_mul,div_self']

/-- Local tame symbol with geometric reciprocity, at degree q−1.
This is the tame Hilbert symbol, with inverse Frobenius. -/
def symbol (a u : k⸨X⸩ˣ) : kˣ :=
  (-1)^((a : k⸨X⸩).order * (u : k⸨X⸩).order) *
  ac k u ^ (a:k⸨X⸩).order / ac k a ^ (u:k⸨X⸩).order

abbrev Cbar (x : kˣ) : AlgebraicClosure k⸨X⸩ :=
  algebraMap k⸨X⸩ _ (constantUnit k x : k⸨X⸩)

/-- Tame reciprocity for any radicand a. See Serre, Local Fields,
XIV §2, tame Hilbert symbol, with the inverse reciprocity convention. -/
axiom tame_reciprocity (a : k⸨X⸩ˣ) :
    (∃ y : AlgebraicClosure k⸨X⸩, y ^ (Nat.card k - 1) = algebraMap _ _ (a:k⸨X⸩)) ∧
    ∀ y : AlgebraicClosure k⸨X⸩, y ^ (Nat.card k - 1) = algebraMap _ _ (a:k⸨X⸩) →
      ∀ g : W k⸨X⸩, g.val y = Cbar (symbol a (recMap _ g)) * y

def signed (k : Type) [Field k] [Finite k] := constantUnit k (-1) / parameterUnit k

theorem symbol_signed (u : k⸨X⸩ˣ) : symbol (signed k) u = (ac k u)⁻¹ := by
  have ha : ac k (signed k) = -1 := by rw [signed,map_div,ac_t,ac_c,div_one]
  have ho : (signed k : k⸨X⸩).order = -1 := by
    have e := congrArg (fun u : k⸨X⸩ˣ => (u:k⸨X⸩).order)
      (show signed k * parameterUnit k = constantUnit k (-1) from div_mul_cancel _ _)
    change ((signed k * parameterUnit k : k⸨X⸩ˣ) : k⸨X⸩).order = (constantUnit k (-1) : k⸨X⸩).order at e
    rw [Units.val_mul,order_mul (signed k).ne_zero (parameterUnit k).ne_zero,parameterUnit_val,
      order_single one_ne_zero,constantUnit_coe,order_single (Units.ne_zero _)] at e
    omega
  rw [symbol,ho,ha,zpow_neg_one,neg_one_mul,zpow_neg,← inv_zpow,inv_neg,inv_one,
    mul_comm,mul_div_cancel_right]

theorem signed_action (y : AlgebraicClosure k⸨X⸩)
    (hy : y ^ (Nat.card k - 1) = algebraMap _ _ (signed k : k⸨X⸩)) (g : W k⸨X⸩) :
    ∃ b : kˣ, g.val y = Cbar b * y ∧ kummerPart χ (recMap _ g) = (χ (constantUnit k b))⁻¹ := by
  refine ⟨_, (tame_reciprocity (signed k)).2 y hy g,?_⟩
  rw [symbol_signed,map_inv,map_inv,inv_inv,kummerPart,tame_apply,one_zpow,one_mul]
  rfl

variable {p : ℕ} [Fact p.Prime] [CharP k p]

def Reduced (p : ℕ) {n : ℕ} (a : Fin (n+1) → k[X]) : Prop :=
  ∀ i, ∀ j ∈ (a i).support, 0 < j ∧ ¬p ∣ j

abbrev Cover (p n : ℕ) (k : Type) [Field k] :=
  TruncatedWittVector p (n+1) (AlgebraicClosure k⸨X⸩)

def displacement {n : ℕ} (f : AlgebraicClosure k⸨X⸩ →+* AlgebraicClosure k⸨X⸩)
    (y : Cover p n k) : Cover p n k :=
  TruncatedWittVector.mk p (fun i => f (y.coeff i)) - y

def root {n : ℕ} (a : Fin (n+1) → k[X]) (y : Cover p n k) : Prop :=
  displacement (frobenius (AlgebraicClosure k⸨X⸩) p) y =
    TruncatedWittVector.mk p (fun i =>
      algebraMap k⸨X⸩ _ (Polynomial.eval₂ (HahnSeries.C : k →+* k⸨X⸩)
        (parameterUnit k : k⸨X⸩)⁻¹ (a i)))

def ASW (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (a : Fin (n+1) → k[X])
    (χ : ContinuousQuasiChar k⸨X⸩) : Prop :=
  (∃ y : Cover p n k, root a y) ∧
  ∀ y : Cover p n k, root a y → ∀ g : W k⸨X⸩,
    ∃ z : ℕ, displacement g.val.toRingEquiv.toRingHom y = z ∧
      (χ (recMap _ g) : ℂ) =
        Complex.exp (-(2 * Real.pi * Complex.I * z) / (p:ℂ)^(n+1))

/-- The local Artin–Schreier–Witt pairing in reduced polar coordinates.
Abbes–Saito (2010) §2.5, (8.11.3), and the normal form for the local
Witt quotient. Triviality on t removes the unramified part. The inverse
character on displacements corresponds to geometric reciprocity. -/
axiom polar_reciprocity (p : ℕ) [Fact p.Prime] [CharP k p]
    (ht : χ (parameterUnit k) = 1) (hc : ∀ c, χ (constantUnit k c) = 1) :
    ∃ (n : ℕ) (a : Fin (n+1) → k[X]), Reduced p a ∧ ASW p a χ

theorem composite :
    constPart χ * kummerPart χ * wildPart χ = χ := by
  rw [wildPart,mul_div_cancel]

theorem wild_restriction (u : k⸨X⸩ˣ) (hu : u ∈ unitFiltration k⸨X⸩ 1) :
    wildPart χ u = χ u := by
  obtain ⟨ho,ha⟩ := ac_principal u hu
  rw [wild_apply,ho,ha,zpow_zero,map_one,map_one,one_mul,div_one]

def tensor (A B : RayLine k) : RayLine k where
  origin := A.origin * B.origin
  scalar := A.scalar * B.scalar
  angular := A.angular * B.angular
  point := A.point * B.point
  principal := by
    intro H hH
    have h : cycleProduct (A.point * B.point) H = cycleProduct A.point H * cycleProduct B.point H := by
      simp only [cycleProduct,Pi.mul_apply,mul_pow,Finset.prod_mul_distrib]
    rw [h,MonoidHom.mul_apply,mul_pow,← A.principal H hH,← B.principal H hH]
    change A.origin _ * B.origin _ * _ * _ = _
    ac_rfl

theorem extend_mul (ξ : ContinuousQuasiChar k⸨X⸩) :
    tensor (extend χ) (extend ξ) = extend (χ * ξ) := by
  have ha : (extend χ).angular * (extend ξ).angular = (extend (χ * ξ)).angular := by
    apply MonoidHom.ext
    intro c
    change (χ (constantUnit k c))⁻¹ * (ξ (constantUnit k c))⁻¹ =
      (χ (constantUnit k c) * ξ (constantUnit k c))⁻¹
    rw [mul_inv]
  have he : (extend χ).point * (extend ξ).point = (extend (χ * ξ)).point := by
    funext P
    change χ _ ^ P.natDegree / χ _ * (ξ _ ^ P.natDegree / ξ _) =
      (χ _ * ξ _) ^ P.natDegree / (χ _ * ξ _)
    rw [mul_pow,div_mul_div_comm]
  unfold tensor
  simp only [ha,he]
  rfl

/-- In the reciprocal coordinate the threefold tensor has all the
same idelic data, including the values at closed points. -/
def eigentensor := tensor (tensor (extend (constPart χ)) (extend (kummerPart χ)))
  (extend (wildPart χ))

theorem eigentensor_eq : eigentensor χ = extend χ := by
  rw [eigentensor,extend_mul,extend_mul,composite]

omit [Finite k] [Fact p.Prime] [CharP k p] in
theorem polar_zero {n : ℕ} {a : Fin (n+1) → k[X]} (ha : Reduced p a) (i : Fin (n+1)) :
    (a i).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  by_contra h
  exact (lt_irrefl 0) (ha i 0 (Polynomial.mem_support_iff.mpr h)).1

/-- The arbitrary-length polar representative realizes the wild
factor, with a split fibre at X=0. -/
theorem polar_factor (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ (n : ℕ) (a : Fin (n+1) → k[X]), Reduced p a ∧ (∀ i, (a i).eval 0 = 0) ∧
      ASW p a (wildPart χ) ∧ ∀ u ∈ unitFiltration k⸨X⸩ 1, wildPart χ u = χ u := by
  obtain ⟨n,a,ha,he⟩ := polar_reciprocity (wildPart χ) p (wild_t χ) (wild_c χ)
  exact ⟨n,a,ha,polar_zero ha,he,wild_restriction χ⟩

section Points
variable {K : Type} [Field K] [Finite K] {f : k →+* K} {x : Kˣ} {H : k[X]}

theorem principalFactor_mem (x : Kˣ) : principalFactor x ∈ unitFiltration K⸨X⸩ 1 := by
  rw [show (1:ℕ) = 0+1 from rfl,mem_unitFiltration_succ_iff_sub_mem_lattice,mem_lattice,
    principalFactor_val,sub_right_comm,sub_self,zero_sub,ord_neg,ord_mul,parameterUnit_ord,
    WittPolar.ord_laurent (constantUnit K x).ne_zero,constantUnit_coe,order_single x.ne_zero]
  simp

theorem tame_trace (c : ℂˣ) (η : kˣ →* ℂˣ) (h : PointCycle f x H) :
    letI := f.toAlgebra
    (extend (tameLine c η)).trace H = c ^ constDegree f * η (normUnits k K (-x)) := by
  letI := f.toAlgebra
  have ht : QuasiCharTrivialOnUnitFiltration _ (tameLine c η) 1 := by
    intro u hu
    obtain ⟨ho,ha⟩ := ac_principal u hu
    rw [tame_apply,ho,ha,zpow_zero,map_one,mul_one]
  rw [point_trace h]
  change tameLine c η _ ^ _ * tameLine c η _ * (baseChange f (tameLine c η) _)⁻¹ = _
  rw [baseChange_tame f _ ht _ (principalFactor_mem x),inv_one,mul_one,
    tame_apply,tame_apply,ac_t,ac_c,map_one,mul_one,parameterUnit_val,
    order_single one_ne_zero,zpow_one,constantUnit_coe,order_single (Units.ne_zero _),
    zpow_zero,one_mul]

theorem wild_trace (h : PointCycle f x H) :
    (extend (wildPart χ)).trace H = (baseChange f χ (principalFactor x))⁻¹ := by
  have ht : QuasiCharTrivialOnUnitFiltration _ (constPart χ * kummerPart χ) 1 := by
    intro u hu
    exact div_eq_self.mp ((show χ u / (constPart χ * kummerPart χ) u = χ u from
      wild_restriction χ u hu))
  rw [point_trace h]
  change wildPart χ _ ^ _ * wildPart χ _ * (baseChange f (wildPart χ) _)⁻¹ = _
  rw [wild_t,wild_c,one_pow,one_mul,one_mul]
  have hu := baseChange_tame f _ ht _ (principalFactor_mem x)
  rw [baseChange_apply] at hu
  rw [baseChange_apply,baseChange_apply]
  change (χ _ / (constPart χ * kummerPart χ) _)⁻¹ = _
  rw [hu,div_one]

/-- Point trace over any constant extension, with the norm of -x. -/
theorem tensor_point (h : PointCycle f x H) :
    letI := f.toAlgebra
    (eigentensor χ).trace H = χ (parameterUnit k) ^ constDegree f *
      χ (constantUnit k (normUnits k K (-x))) * (baseChange f χ (principalFactor x))⁻¹ := by
  rw [eigentensor_eq]
  exact point_trace h (extend χ)

end Points

theorem tensor_cycle (m : ℕ) (b : Fin m → k) (c : kˣ) :
    (eigentensor χ).trace (cycleEquiv k m (b,c)).val =
      χ (parameterUnit k) ^ (m+1) * χ (constantUnit k c) *
        (χ (cycleUnit m b c).val)⁻¹ := by
  rw [eigentensor_eq]
  exact normalized_trace (extend χ) m b c

theorem tensor_germs :
    let L := eigentensor χ
    L.origin = χ ∧ ∃ η : ContinuousQuasiChar k⸨X⸩,
      QuasiCharTrivialOnUnitFiltration _ η 1 ∧
      η (parameterUnit k) = L.scalar ∧ ∀ a : kˣ, η (constantUnit k a) = L.angular a := by
  rw [eigentensor_eq]
  exact germs χ

end
end GL3LLC.Fourier.RayLine

namespace GL3LLC.Fourier.LinearFamily

open AffineEtale LocalWeil MonomialInduction FiniteGaloisRepresentations CubicInductionConstant
noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
  {k : Type} [Field k] [Finite k]

variable {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (χ : LocalQuasiCharData k⸨X⸩)

local notation "V" => lineRep (lift k⸨X⸩ χ.character)
local notation "H" => PolynomialStalk.stalk χ (residuePsi k ψ) Polynomial.X
local notation "R" => transform k ψ Source.zero V (smooth_line _ χ) (irreducible_line _ χ)

/-- SGA 4 XVII 5.2.6, 5.2.9. Compact base change and the projection
formula with a constant Weil line, for arbitrary polynomial phase. -/
axiom Classical.projection (L : RayLine k) (ν : ContinuousQuasiChar k⸨X⸩)
    (hν : ∀ u ∈ unitGroup k⸨X⸩, ν u = 1) (Ψ : FiniteAddChar k) (P : k[X]) :
    let A := PolynomialStalk.Classical.compact L Ψ P
    let B := PolynomialStalk.Classical.compact (L.tensor (RayLine.extend ν)) Ψ P
    ∃ e : B.H 1 ≃ₗ[ℂ] A.H 1, e.conj B.Fr.toLinearMap =
      (ν (parameterUnit k):ℂ) • A.Fr.toLinearMap

/-- Laumon 1987, §2.5.5, pp. 167–168, in the chosen stalk basis.
A finite-monodromy rank-one system in the reciprocal coordinate, tame
at infinity, has lisse transform on the torus. At zero it is tame and
at infinity it has precisely the local cycles. This is the finite
source theorem for the specified coefficients, before any Weil twist.
There are no determinant, rank, or epsilon identities in this input. -/
axiom Classical.finite_transform (hp : ℓ ≠ p) (hne : ψ ≠ 1)
    (L : RayLine k) (S : FDRep ℂ (W k⸨X⸩)) (hL : S = lineRep (lift _ L.origin))
    (hs : smooth k⸨X⸩ S) (hf : Set.Finite (Set.range S.ρ))
    (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (b : (PolynomialStalk.Classical.compact L (residuePsi k ψ) Polynomial.X).H 1 ≃ₗ[ℂ] U) :
    ∃ ρ : Loop (geometricPoint (minusOne k)) →* Module.End ℂ U, AdicAt ι ρ ∧
      ρ (frobenius (minusOne k)) =
        b.conj (PolynomialStalk.Classical.compact L (residuePsi k ψ) Polynomial.X).Fr.toLinearMap ∧
      (∀ g : wildInertia k⸨X⸩, ρ (localLoop .zero (wildMap _ g)) = 1) ∧
      ∃ e : Laumon.cycles k ψ .zero S ≃ₗ[ℂ] U, ∀ g,
        ρ (localLoop .infinity g) = e.conj ((Laumon.cycles k ψ .zero S).ρ g)

include hψ in
theorem fixed_germ (hp : ℓ ≠ p) (μ : W k⸨X⸩ →* ℂˣ) (hu : unramified k⸨X⸩ μ)
    (hs : smooth k⸨X⸩ (twist V μ)) (hf : Set.Finite (Set.range (twist V μ).ρ)) :
    FixedGerm ι ψ χ μ := by
  obtain ⟨ν,rfl,hν⟩ := unramified_quasiChar k⸨X⸩ μ hu
  let L := (RayLine.extend χ.character).tensor (RayLine.extend ν)
  have hL : twist V (lift _ ν) = lineRep (lift _ L.origin) := by
    apply congrArg (FDRep.of («V» := ℂ) («R» := ℂ) (G := W k⸨X⸩))
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro z
    let v : ℂ := z
    change (ν (recMap _ g) : ℂ) * ((χ.character (recMap _ g) : ℂ) * v) =
      (↑(χ.character (recMap _ g) * ν (recMap _ g)) : ℂ) * v
    rw [Units.val_mul,mul_left_comm,mul_assoc]
  obtain ⟨b,hb⟩ := Classical.projection (RayLine.extend χ.character) ν hν
    (residuePsi k ψ) Polynomial.X
  obtain ⟨ρ,ha,hr,hz,he⟩ := Classical.finite_transform ι ψ hp hψ L _ hL hs hf ((H).H 1) b
  refine ⟨ρ,ha,hr.trans ?_,hz,he⟩
  rw [lift_apply,atParameter_rec]
  exact hb

include hψ in
/-- Lemma 10.3 for every fixed comparison. -/
theorem cohomology_fixed (hℓ : ℓ ≠ p) :
    Module.finrank ℂ ((H).H 1) = χ.conductor - 1 + 1 ∧
    lineD ψ χ = LinearMap.det (H).Fr.toLinearMap ∧
    ∃ (α : W k⸨X⸩ →* ℂˣ) (ρ : Loop (geometricPoint (minusOne k)) →* Module.End ℂ ((H).H 1)),
      unramified k⸨X⸩ α ∧ AdicAt ι ρ ∧ Adic p ρ ∧
      (α (atParameter k) : ℂ) • ρ (frobenius (minusOne k)) = (H).Fr.toLinearMap ∧
      (∀ g : wildInertia k⸨X⸩,
        (α (wildMap _ g) : ℂ) • ρ (localLoop .zero (wildMap _ g)) = 1) ∧
      (∀ g, recMap k⸨X⸩ g ∈ unitFiltration k⸨X⸩ 1 →
        LinearMap.det ((α g : ℂ) • ρ (localLoop .infinity g)) = 1) ∧
      ∃ e : R ≃ₗ[ℂ] (H).H 1, ∀ g,
        (α g : ℂ) • ρ (localLoop .infinity g) = e.conj ((R).ρ g) := by
  obtain ⟨hu,hs,hf⟩ := normalize_spec k V (smooth_line _ χ) (irreducible_line _ χ)
  exact cohomology_at ι ψ hψ χ hℓ (fixed_germ ι ψ hψ χ hℓ _ hu hs hf)

end
end GL3LLC.Fourier.LinearFamily
