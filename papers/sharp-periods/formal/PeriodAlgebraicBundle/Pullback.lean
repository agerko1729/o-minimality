module

public import PeriodAlgebraicBundle.FieldPoint

@[expose] public section

/-! # Pulling the connection along a field derivation -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.FieldPoint
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
variable {X : Schemes.Space} {L : Type} [Field L] [Algebra ℂ L]
variable {M : X.left.Modules} (p : FieldPoint X L) (F : Connection M) (δ : Derivation ℂ L L)

/-- A representation of the tangent of a field-valued point in local vector fields. -/
structure Direction (U : Op X) (hx : p.center ∈ U.val) where
  n : ℕ
  d : Fin n → Derivation ℂ (Op.ring U) (Op.ring U)
  c : Fin n → L
  chain : Fields.Decomposes d c δ (p.onRing U hx)

def direction (C : Chart M) (h : p.center ∈ C.U.val) : Direction p δ C.U h where
  n := C.n
  d := C.d
  c i := δ (p.onRing C.U h (C.t i))
  chain := Fields.decompose C.d δ (p.onRing C.U h) C.coordinates

variable {p δ} {U : Op X} {h : p.center ∈ U.val} (D : Direction p δ U h)

def Direction.contract (a : Op.sections U M) : p.space M :=
  ∑ i, D.c i • p.push M U h ((F.affine U).apply (D.d i) a)

def Direction.smaller (V : Op X) (hv : p.center ∈ V.val) (e : V ≤ U) : Direction p δ V hv where
  n := D.n
  d := Op.prolong U V e ∘ D.d
  c := D.c
  chain := Fields.pull _ _ _ _ _ _ _ (AlgHom.ext (p.on_res U h V e hv)) (Op.etale ..)
    (fun i => Op.related U V e (D.d i)) D.chain

theorem Direction.cut (a : Op.sections U M) (V : Op X) (hv : p.center ∈ V.val) (e : V ≤ U) :
    (D.smaller V hv e).contract F (Stalk.cut M (show V.val ≤ U.val from e) a) = D.contract F a := by
  unfold Direction.contract
  refine Finset.sum_congr rfl fun i _ => ?_
  change D.c i • p.push M V hv ((F.affine V).apply (Op.prolong U V e (D.d i)) _) = _
  rw [← F.res e (Op.related U V e (D.d i)),p.push_cut M U V e hv]

theorem Direction.leibniz (a : Op.ring U) (w : Op.sections U M) :
    D.contract F (a • w) =
      δ (p.onRing U h a) • p.push M U h w + p.onRing U h a • D.contract F w := by
  simp only [Direction.contract,(F.affine U).leibniz,map_add,p.push_smul,smul_add,smul_smul,
    Finset.sum_add_distrib,Finset.smul_sum,← Finset.sum_smul]
  rw [D.chain]
  simp only [mul_comm]

end SharpPeriods.AlgebraicBundle.FieldPoint


end

/-! ## Arbitrary local fields determine the same pullback connection -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.FieldPoint
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
variable {X : Schemes.Space} {L : Type} [Field L] [Algebra ℂ L]
variable {M : X.left.Modules} (p : FieldPoint X L) (F : Connection M) (δ : Derivation ℂ L L)

/-- Leibniz rule for a pullback to the field point. -/
def Leibniz (B : p.space M →+ p.space M) :=
  ∀ a w, B (a • w) = δ a • w + a • B w

/-- Formula for an arbitrary decomposition of the derivative of the
field point in vector fields on any affine neighborhood. -/
def Computes (B : p.space M →+ p.space M) :=
  ∀ U hx (D : Direction p δ U hx) w, B (p.push M U hx w) = D.contract F w

variable (C : Chart M) (hx : p.center ∈ C.U.val)
    {V : Op X} (h : V ≤ C.U) (hv : p.center ∈ V.val) (D : Direction p δ V hv)

theorem contract_on (a : C.sections) :
    D.contract F (Stalk.cut M (show V.val ≤ C.U.val from h) a) = (p.direction δ C hx).contract F a := by
  unfold Direction.contract
  simp only [Equation.contract F C V h,map_sum,p.push_smul,p.push_cut M C.U V h hv,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,← D.chain _,p.on_res C.U hx V h hv]
  rfl

theorem coherent (B : p.space M →+ p.space M) (hb : Leibniz p δ B)
    (he : ∀ j, B (p.push M C.U hx (C.frame j)) = (p.direction δ C hx).contract F (C.frame j)) :
    Computes p F δ B := by
  have on_sub (V : Op X) (h : V ≤ C.U) (hv : p.center ∈ V.val) (D : Direction p δ V hv) (a : Op.sections V M) :
      B (p.push M V hv a) = D.contract F a := by
    let k : V.val ≤ C.U.val := h
    have hi (i) : B (p.push M V hv (C.basis.frame k i)) = D.contract F (C.basis.frame k i) := by
      have e : Stalk.cut M k (C.frame i) = C.basis.frame k i := C.basis.res le_rfl k i
      rw [← e,p.push_cut M C.U V h hv,he,contract_on p F δ C hx h hv D]
    have hh (b : Op.ring V) (i) : B (p.push M V hv (b • C.basis.frame k i)) =
        D.contract F (b • C.basis.frame k i) := by
      rw [p.push_smul,hb,D.leibniz,hi]
    rw [← (C.basis.frame k).sum_repr a]
    simp only [map_sum,hh,Direction.contract,Finset.smul_sum]
    rw [Finset.sum_comm]
  intro U hu D a
  obtain ⟨V,hv,k⟩ := Op.neighborhood (U.val ⊓ C.U.val) p.center ⟨hu,hx⟩
  have e : V ≤ U := k.trans inf_le_left
  have f : V ≤ C.U := k.trans inf_le_right
  have hg := on_sub V f hv (D.smaller V hv e) (Stalk.cut M (show V.val ≤ U.val from e) a)
  rwa [p.push_cut M U V e hv,D.cut] at hg

end SharpPeriods.AlgebraicBundle.FieldPoint


end

/-! ## Extension in a finite basis -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Evaluation

variable {L B : Type} [Field L] [Algebra ℂ L] [AddCommGroup B] [Module L B]
    {r : ℕ} (e : Module.Basis (Fin r) L B) (δ : Derivation ℂ L L) (c : Fin r → B)

def fromBasis : B →+ B where
  toFun x := ∑ i, (δ (e.repr x i) • e i + e.repr x i • c i)
  map_add' x y := by
    simp only [map_add,Finsupp.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_zero' := by simp

theorem rule (a : L) (x : B) : fromBasis e δ c (a • x) = δ a • x + a • fromBasis e δ c x := by
  change ∑ i, (δ (e.repr (a • x) i) • e i + e.repr (a • x) i • c i) =
    δ a • x + a • ∑ i, (δ (e.repr x i) • e i + e.repr x i • c i)
  conv_rhs => lhs; rw [← e.sum_repr x]
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,δ.leibniz,add_smul,smul_add,smul_smul,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (e.repr x _) (δ a)]
  abel

theorem on_basis (j : Fin r) : fromBasis e δ c (e j) = c j := by
  change ∑ i, (δ (e.repr (e j) i) • e i + e.repr (e j) i • c i) = _
  simp [Finsupp.single_apply,apply_ite]

theorem determined (A : B →+ B) (h : ∀ a w, A (a • w) = δ a • w + a • A w)
    (he : ∀ i, A (e i) = c i) : A = fromBasis e δ c := by
  apply AddMonoidHom.ext
  intro w
  conv_lhs => rw [← e.sum_repr w,map_sum]
  simp only [h,he]
  rfl

end SharpPeriods.AlgebraicBundle.Evaluation


end

/-! ## Pullback of the connection to any field-valued point -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.FieldPoint
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
variable {X : Schemes.Space} {L : Type} [Field L] [Algebra ℂ L]
variable {M : X.left.Modules} (p : FieldPoint X L) (F : Connection M) (δ : Derivation ℂ L L)

def inBasis (C : Chart M) (h : p.center ∈ C.U.val) :=
  Evaluation.fromBasis (p.basis C h) δ (fun i => (p.direction δ C h).contract F (C.frame i))

theorem inBasis_rule (C : Chart M) (h : p.center ∈ C.U.val) : p.Leibniz δ (p.inBasis F δ C h) :=
  Evaluation.rule _ _ _

theorem inBasis_computes (C : Chart M) (h : p.center ∈ C.U.val) : p.Computes F δ (p.inBasis F δ C h) :=
  p.coherent F δ C h _ (p.inBasis_rule F δ C h) (fun j => by
    rw [← p.basis_apply,inBasis,Evaluation.on_basis])

theorem determined (C : Chart M) (h : p.center ∈ C.U.val) (B : p.space M →+ p.space M)
    (hl : p.Leibniz δ B) (hc : p.Computes F δ B) : B = p.inBasis F δ C h :=
  Evaluation.determined _ _ _ _ hl (fun j => by rw [p.basis_apply,hc _ _ (p.direction δ C h)])

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem exists_derivative : ∃! D, p.Leibniz δ D ∧ p.Computes F δ D := by
  obtain ⟨C,h,_⟩ := shrink M ⊤ p.center (by trivial)
  exact ⟨_,⟨p.inBasis_rule F δ C h,p.inBasis_computes F δ C h⟩,fun y hy => p.determined F δ C h y hy.1 hy.2⟩

/-- The covariant derivative along a field-valued point. -/
def derivative : p.space M →+ p.space M := (p.exists_derivative F δ).exists.choose

theorem leibniz : p.Leibniz δ (p.derivative F δ) := (p.exists_derivative F δ).exists.choose_spec.1

theorem computes : p.Computes F δ (p.derivative F δ) := (p.exists_derivative F δ).exists.choose_spec.2

theorem derivative_eq (C : Chart M) (h : p.center ∈ C.U.val) : p.derivative F δ = p.inBasis F δ C h :=
  p.determined F δ C h _ (p.leibniz F δ) (p.computes F δ)

end SharpPeriods.AlgebraicBundle.FieldPoint


end

/-! ## Connection matrices of the field-valued pullback -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.FieldPoint
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
variable {X : Schemes.Space} {L : Type} [Field L] [Algebra ℂ L]
variable {M : X.left.Modules} (p : FieldPoint X L) (F : Connection M) (δ : Derivation ℂ L L)

variable (C : Chart M) (h : p.center ∈ C.U.val) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

def coeff (i j : Fin C.r) := ∑ k, δ (p.onRing C.U h (C.t k)) * p.onRing C.U h (C.matrix F k i j)

theorem matrix (i : Fin C.r) :
    p.derivative F δ (p.basis C h i) = ∑ j, p.coeff F δ C h i j • p.basis C h j := by
  have e (k) : (F.affine C.U).apply (C.d k) (C.frame i) = ∑ j, C.matrix F k i j • C.frame j :=
    Variation.basis_system (F.affine C.U) C.d C.frame k i
  rw [basis_apply,p.computes F δ _ _ (p.direction δ C h)]
  change ∑ k, δ (p.onRing C.U h (C.t k)) • p.push M C.U h ((F.affine C.U).apply (C.d k) (C.frame i)) = _
  simp only [e,map_sum,p.push_smul,Finset.smul_sum,smul_smul,coeff,Finset.sum_smul,basis_apply]
  rw [Finset.sum_comm]

theorem row (w : Fin C.r → L) :
    p.derivative F δ ((p.basis C h).equivFun.symm w) =
      (p.basis C h).equivFun.symm (fun i => δ (w i) + ∑ j, w j * p.coeff F δ C h j i) := by
  simp only [Module.Basis.equivFun_symm_apply,map_sum,p.leibniz F δ _ _,p.matrix F δ,Finset.smul_sum,smul_smul,
    Finset.sum_add_distrib,add_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

end SharpPeriods.AlgebraicBundle.FieldPoint
