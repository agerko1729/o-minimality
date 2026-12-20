module

public import PeriodAlgebraicBundle.Pullback
public import PeriodAlgebraicBundle.Traits
public import PeriodMixed.Theorem
public import PeriodAlgebraicBundle.FunctionField

@[expose] public section

/-! # Integrability after arbitrary pullback to a field -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.FieldPoint

open AlgebraicGeometry
open scoped AlgebraicGeometry
variable {X : Schemes.Space} {L : Type} [Field L] [Algebra ℂ L]
variable {M : X.left.Modules} [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (p : FieldPoint X L) (F : Connection M) (δ ε η : Derivation ℂ L L) (C : Chart M) (h : p.center ∈ C.U.val)

theorem on_push (a : C.sections) :
    p.derivative F δ (p.push M C.U h a) =
      ∑ i, δ (p.onRing C.U h (C.t i)) • p.push M C.U h ((F.affine C.U).apply (C.d i) a) :=
  p.computes F δ C.U h (p.direction δ C h) a

theorem on_basis (A : p.space M →+ p.space M) (hl : p.Leibniz δ A)
    (he : ∀ j, A (p.push M C.U h (C.frame j)) = p.derivative F δ (p.push M C.U h (C.frame j))) :
    A = p.derivative F δ := by
  rw [p.derivative_eq F δ C h]
  exact p.determined F δ C h A hl (p.coherent F δ C h A hl (fun j => (he j).trans (p.computes F δ _ _ _ _)))

omit [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
private theorem sub_rule (a b : L) (x : p.space M) : (a-b) • x = a • x - b • x := sub_smul a b x

def fields : Derivation ℂ L L →ₗ[L] p.space M →+ p.space M where
  toFun := fun δ => p.derivative F δ
  map_add' δ ε := by
    obtain ⟨C,h,_⟩ := shrink M ⊤ p.center (by trivial)
    symm
    refine on_basis p F _ C h _ ?_ ?_
    · intro a w
      simp only [AddMonoidHom.add_apply,p.leibniz F _ _ _,Derivation.add_apply,add_smul,smul_add]
      abel
    intro j
    simp only [AddMonoidHom.add_apply,p.on_push,Derivation.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' b δ := by
    obtain ⟨C,h,_⟩ := shrink M ⊤ p.center (by trivial)
    symm
    refine on_basis p F _ C h _ ?_ ?_
    · intro a w
      simp only [RingHom.id_apply,AddMonoidHom.smul_apply,p.leibniz F _ _ _,Derivation.smul_apply,smul_add,
        smul_smul,smul_eq_mul,mul_comm]
    intro j
    simp only [RingHom.id_apply,AddMonoidHom.smul_apply,p.on_push,Derivation.smul_apply,smul_smul,smul_eq_mul,
      Finset.smul_sum]

variable (he : ∀ a, η a = δ (ε a) - ε (δ a))

include he in
theorem bracket_push (a : C.sections) :
    p.derivative F η (p.push M C.U h a) =
      p.derivative F δ (p.derivative F ε (p.push M C.U h a)) -
        p.derivative F ε (p.derivative F δ (p.push M C.U h a)) := by
  let B := fun i => (F.affine C.U).apply (C.d i)
  have sym (j k) : B j (B k a) = B k (B j a) := by
    have hh := (F.affine C.U).bracket (C.d j) (C.d k) 0 (fun z => by rw [C.coordinates.commute j k,sub_self];rfl) a
    rw [map_zero,AddMonoidHom.zero_apply] at hh
    exact sub_eq_zero.mp hh.symm
  let S := fun (x y : Derivation ℂ L L) => ∑ i, ∑ j,
    (x (p.onRing C.U h (C.t i)) * y (p.onRing C.U h (C.t j))) • p.push M C.U h (B j (B i a))
  have hs : S ε δ = S δ ε := by
    unfold S
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm,sym]
  let D := fun (x y : Derivation ℂ L L) => ∑ i, x (y (p.onRing C.U h (C.t i))) • p.push M C.U h (B i a)
  have hh (x y : Derivation ℂ L L) :
      p.derivative F x (p.derivative F y (p.push M C.U h a)) = D x y + S y x := by
    simp only [p.on_push,map_sum,p.leibniz F _ _ _,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
    rfl
  rw [hh,hh,hs,add_sub_add_right_eq_sub]
  simp only [p.on_push,he,sub_rule,Finset.sum_sub_distrib]
  rfl

include he in
theorem bracket (w : p.space M) :
    p.derivative F η w = p.derivative F δ (p.derivative F ε w) - p.derivative F ε (p.derivative F δ w) := by
  let A := (p.derivative F δ).comp (p.derivative F ε) - (p.derivative F ε).comp (p.derivative F δ)
  obtain ⟨U,hU,_⟩ := shrink M ⊤ p.center (by trivial)
  have e : A = p.derivative F η := on_basis p F η U hU A (by
    intro a x
    simp only [A,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,p.leibniz F _ _ _,map_add,he,sub_rule,smul_sub]
    abel) (fun j => (p.bracket_push F δ ε η U hU he _).symm)
  exact DFunLike.congr_fun e.symm w

/-- Pullback along an arbitrary field-valued point, as an integrable connection. -/
def connection : FormalConnection.Flat L (p.space M) :=
  ⟨p.fields F,fun δ => p.leibniz F δ,p.bracket F⟩

end SharpPeriods.AlgebraicBundle.FieldPoint


end

/-! ## Partial derivatives of the connection at a field-valued point -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.FieldPoint

open AlgebraicGeometry SharpPeriods.Lattice
open scoped AlgebraicGeometry
variable {X : Schemes.Space} {L : Type} [Field L] [Algebra ℂ L]
variable {M : X.left.Modules} [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (p : FieldPoint X L) (F : Connection M) {n : ℕ} (D : Calculus L (Fin n))

def ComplexLinear := ∀ i z, D.diff i (algebraMap ℂ L z) = 0

variable (hs : ComplexLinear D) (hc : Spread.Commuting D)

def vectorField (i : Fin n) := toDer ⟨D.diff i,D.product i⟩ (hs i)

def partials : Descent.Connection D (p.space M) where
  op i := p.derivative F (vectorField D hs i)
  product i := p.leibniz F (vectorField D hs i)
  commute i j x := by
    have he := (p.connection F).bracket (vectorField D hs i) (vectorField D hs j) 0
      (fun a => (sub_eq_zero.mpr (hc i j a)).symm) x
    rw [map_zero,AddMonoidHom.zero_apply] at he
    exact sub_eq_zero.mp he.symm

theorem partials_matrix (C : Chart M) (h : p.center ∈ C.U.val) (i j k) :
    (p.partials F D hs hc).matrix (p.basis C h).equivFun i j k =
      ∑ t, D.diff i (p.onRing C.U h (C.t t)) * p.onRing C.U h (C.matrix F t j k) := by
  let e := (p.basis C h).equivFun
  change e (p.derivative F _ (e.symm (Pi.single j 1))) k = _
  rw [p.row,e.apply_symm_apply]
  let B : Fin n → Matrix _ _ _ := fun t => p.coeff F (vectorField D hs t) C h
  exact congrFun (D.acts_standard B i j) k

end SharpPeriods.AlgebraicBundle.FieldPoint


end

/-! ## Geometric origin need only hold at the generic points -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open AlgebraicGeometry SharpPeriods.Lattice Horizontal.Principal
open scoped AlgebraicGeometry
variable {X : Schemes.Space} {M : X.left.Modules}
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)

/-- Geometric origin at the function fields of the components. Coordinates
are separating transcendence bases. Both the field and the vector space
come directly from the stalk. -/
def Origin : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] (p : FieldPoint X L), p.Generic →
    ∀ (n : ℕ) [Algebra (FunctionField n) L] [Module.Finite (FunctionField n) L],
    (∀ z, algebraMap ℂ L z = algebraMap (FunctionField n) L (coefficients z)) →
    ∀ (D : Calculus L (Fin n)), Descent.Extends D ordinary →
    ∀ (hs : FieldPoint.ComplexLinear D) (hc : Spread.Commuting D), Mixed.Origin (p.partials F D hs hc)

namespace Chart

variable (C : Chart M) (s : C.Pieces)

def differential : Descent.Connection (C.generic s).D ((C.origin s).space M) :=
  (C.origin s).partials F (C.generic s).D (constants C.Q (C.generic s)) (C.generic s).commutes

theorem matrix_differential :
    (C.differential F s).matrix ((C.origin s).basis C (C.center s)).equivFun = (C.system F s).atPoint (C.generic s) := by
  funext i j k
  refine ((C.origin s).partials_matrix F (C.generic s).D _ _ C (C.center s) i j k).trans ?_
  rw [exact_map]
  have ht (t) : (C.generic s).D.diff i (C.into s (C.t t)) = if i=t then 1 else 0 :=
    axes C.Q rfl (C.generic s) i t
  simp only [ht,ite_mul,one_mul,zero_mul]
  simp
  exact (evaluated C.Q rfl (C.generic s) (C.matrix F) i j k).symm

theorem geometric (h : Mixed.Origin (C.differential F s)) : Mixed.Geometric (C.part s) (C.system F s).localMatrix :=
  Mixed.equation (C.system F s) (C.generic s) _ _ h (C.matrix_differential F s)

end Chart

theorem Origin.at_generic (h : Origin F) (C : Chart M) (s : C.Pieces) (hp : (C.origin s).Generic) :
    Mixed.Origin (C.differential F s) := by
  let T := C.generic s
  exact h T.K (C.origin s) hp C.n T.coordinates.constants T.D T.extension_rule _ _
theorem Origin.frames (h : Origin F) : DefinableFrames F := by
  intro C s
  have hg := C.geometric F s (Origin.at_generic F h C s (C.function_field s))
  exact (hg.admissible (C.part_signs s)).unrestricted

end SharpPeriods.AlgebraicBundle
