module

public import PeriodBoundaryLattice.Uniqueness

@[expose] public section

/-!
# The Deligne lattice with a free basis and explicit logarithmic action
-/

namespace SharpPeriods.BoundaryLattice

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm

set_option autoImplicit false

noncomputable section

/-!
## The meromorphic logarithmic connection and horizontal matrices
-/

section d3op

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}

abbrev Sq (R : Type) (r : ℕ) := Matrix (Fin r) (Fin r) R
abbrev Rect (R : Type) (r s : ℕ) := Matrix (Fin r) (Fin s) R

variable (A : Sq K r)
def operator : Row K r →+ Row K r where
  toFun x j := euler.op (x j) + ∑i,x i*A i j
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib];abel

theorem product (a : K) (x : Row K r) : operator A (a • x) = euler.op a • x + a • operator A x := by
  ext j
  change euler.op (a*x j) + ∑ i,(a*x i)*A i j = euler.op a*x j + a*(euler.op (x j) + ∑i,x i*A i j)
  rw [euler.product,mul_add,Finset.mul_sum,add_assoc]
  simp only [mul_assoc]

def connection : EulerOp O (Row K r) where
  t := X
  constants := constant.comp (Rat.castHom ℂ)
  op := operator A
  linear a x := by
    rw [←IsScalarTower.algebraMap_smul K,product,RingHom.comp_apply,euler_const,zero_smul,zero_add]
    exact IsScalarTower.algebraMap_smul K _ _
  shift x := by
    rw [←IsScalarTower.algebraMap_smul K,product,euler_X]
    simp only [IsScalarTower.algebraMap_smul]

def Horizontal (B : Sq K s) (U : Rect K r s) := U.map euler.op + U*B=A*U

variable {A} {B : Sq K s} {U : Rect K r s}

theorem Horizontal.commutes (h : Horizontal A B U) :
    Semiconj U.vecMulLinear (connection A).op (connection B).op := by
  intro x
  change ((fun i=>euler.op (x i)) + x ᵥ* A) ᵥ* U =
    (fun i=>euler.op ((x ᵥ* U) i)) + (x ᵥ* U) ᵥ* B
  rw [add_vecMul,vecMul_vecMul,vecMul_vecMul,←h,vecMul_add,←add_assoc]
  congr 1
  ext i
  simp only [vecMul,dotProduct,map_sum,euler.product,Finset.sum_add_distrib,Pi.add_apply,Matrix.map_apply]

theorem horizontal_iff : Horizontal A B U ↔ Semiconj U.vecMulLinear (connection A).op (connection B).op := by
  refine ⟨Horizontal.commutes,fun h => ?_⟩
  ext i j
  let x : Row K r := Pi.single i 1
  have hz : (fun a=>euler.op (x a))=0 := by
    ext a
    simp only [x,Pi.single_apply,Pi.zero_apply]
    split
    · simpa only [map_one] using euler_const 1
    · exact map_zero _
  have he := h x
  change ((fun i=>euler.op (x i)) + x ᵥ* A) ᵥ* U = (fun i=>euler.op ((x ᵥ* U) i)) + (x ᵥ* U) ᵥ* B at he
  rw [hz,zero_add,vecMul_vecMul,vecMul_vecMul] at he
  simp only [x,single_vecMul,one_smul] at he
  exact congrFun he.symm j

def right {R : Type} [CommRing R] (U : Sq R r) (h : IsUnit U) : Row R r ≃ₗ[R] Row R r where
  __ := U.vecMulLinear
  invFun v := v ᵥ* U⁻¹
  left_inv x := by change (x ᵥ* U) ᵥ* U⁻¹=x;rw [vecMul_vecMul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),vecMul_one]
  right_inv x := by change (x ᵥ* U⁻¹) ᵥ* U=x;rw [vecMul_vecMul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h),vecMul_one]

theorem Horizontal.mul {v : ℕ} {C : Sq K v} {V : Rect K s v} (h : Horizontal A B U) (g : Horizontal B C V) :
    Horizontal A C (U*V) := by
  apply horizontal_iff.mpr
  intro x
  have he := (congrArg V.vecMulLinear (h.commutes x)).trans (g.commutes _)
  change ((connection A).op x ᵥ* U) ᵥ* V = (connection C).op ((x ᵥ* U) ᵥ* V) at he
  rwa [vecMul_vecMul,vecMul_vecMul] at he

theorem Horizontal.inv {A B U : Sq K r} (h : Horizontal A B U) (hu : IsUnit U) : Horizontal B A U⁻¹ := by
  let e := right U hu
  apply horizontal_iff.mpr
  intro x
  change e.symm ((connection B).op x) = (connection A).op (e.symm x)
  apply e.injective
  have hh : Semiconj e _ _ := h.commutes
  rw [hh,e.apply_symm_apply,e.apply_symm_apply]

end d3op

/-!
## The residue on a free logarithmic frame
-/

section d3regular

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}

theorem rows_vec {R L : Type} [CommRing R] [CommRing L] (f : R →+* L) (x : Row R r) (U : Rect R r s) :
    BoundaryFlag.rows f s (x ᵥ* U) = BoundaryFlag.rows f r x ᵥ* U.map f := by
  ext i
  change f (∑j,x j * U j i) = ∑j,f (x j)*f (U j i)
  simp only [map_sum,map_mul]

theorem embed_vec (x : Row O r) (U : Rect O r s) : embed s (x ᵥ* U) = embed r x ᵥ* U.map inc :=
  rows_vec inc x U
theorem red_vec (x : Row O r) (U : Rect O r s) : red s (x ᵥ* U) = red r x ᵥ* U.map origin :=
  rows_vec origin x U

variable (H : Sq O r)
def action (x : Row O r) : Row O r := X • (fun j=>(derivative 0).op (x j)) + x ᵥ* H

theorem acts (x : Row O r) : (connection (H.map inc)).op (embed r x) = embed r (action H x) := by
  rw [action,map_add,embed_vec]
  ext i
  change euler.op (inc (x i)) + _ = inc (X*(derivative 0).op (x i)) + _
  rw [map_mul,←differential_inc];rfl

theorem reduces (x : Row O r) : red r (action H x) = red r x ᵥ* H.map origin := by
  rw [action,map_add,(red r).map_smulₛₗ,show place.residue X=0 from rfl,zero_smul,zero_add,red_vec]

theorem runs (q : List ℚ) (x : Row O r) :
    ∃ y, (connection (H.map inc)).run q (embed r x) = embed r y ∧
      red r y = red r x ᵥ* factors (RingHom.id ℂ) (H.map origin) q := by
  induction q generalizing x with
  | nil => exact ⟨x,rfl,(vecMul_one _).symm⟩
  | cons a q ih =>
    let v := action H x - (constant (a:ℂ):O) • x
    have he : (connection (H.map inc)).step a (embed r x) = embed r v := by
      rw [EulerOp.apply_step,acts]
      simp only [v,map_sub,map_smul]
      rfl
    have hv : red r v = red r x ᵥ* (H.map origin - (a:ℂ) • 1) := by
      simp only [v,map_sub,reduces,(red r).map_smulₛₗ,vecMul_sub,vecMul_smul,vecMul_one]
      rfl
    obtain ⟨y,hy,h⟩ := ih v
    refine ⟨y,by rw [EulerOp.run,AddMonoidHom.comp_apply,he,hy],?_⟩
    rw [h,hv,vecMul_vecMul];rfl

theorem tame_iff (q : List ℚ) :
    (connection (H.map inc)).Tame (standard r) q ↔ factors (RingHom.id ℂ) (H.map origin) q=0 := by
  constructor
  · intro h
    ext i j
    let x : Row O r := fun k=>constant (Pi.single (M:=fun _=>ℂ) i 1 k)
    obtain ⟨y,hy,he⟩ := runs H q x
    have hz := h.factors (show embed r x∈standard r from ⟨_,rfl⟩)
    rw [hy] at hz
    rw [(reduced y).mp hz,show red r x=Pi.single i 1 from rfl,single_vecMul,one_smul] at he
    exact congrFun he.symm j
  intro h
  constructor
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(acts H x).symm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,he⟩ := runs H q x
  rw [hy]
  exact (reduced y).mpr (by rw [he,h,vecMul_zero])

def Labels (S : Set ℚ) (M : Sq ℂ r) : Prop :=
  ∃ q : List ℚ, (∀a∈q,a∈S) ∧ factors (RingHom.id ℂ) M q=0

theorem normal_iff (S : Set ℚ) : Normal (connection (H.map inc)) S (standard r) ↔ Labels S (H.map origin) := by
  constructor
  · rintro ⟨_,_,q,hq,hh⟩
    exact ⟨q,hq,(tame_iff H q).mp hh⟩
  rintro ⟨q,hq,hh⟩
  exact ⟨finite r,full r,q,hq,(tame_iff H q).mpr hh⟩

def regular (B : Rect ℂ r s) : Rect O r s := B.map constant
def fixed (B : Rect ℂ r s) := (regular B).map inc
theorem normal_constant {S : Set ℚ} {B : Sq ℂ r} (h : Labels S B) : Normal (connection (fixed B)) S (standard r) :=
  (normal_iff (regular B) _).mpr h

theorem factors_zero (B : Sq ℂ r) (m : ℕ) : factors (RingHom.id ℂ) B (List.replicate m 0)=B^m := by
  induction m with
  | zero => simp [factors]
  | succ m ih => simp [List.replicate_succ,factors,ih,pow_succ']

theorem nil_labels {B : Sq ℂ r} (hb : IsNilpotent B) : Labels {0} B := by
  obtain ⟨n,hn⟩ := hb
  exact ⟨List.replicate n 0,by simp,by rw [factors_zero,hn]⟩

end d3regular

/-!
## The Deligne lattice with a free basis and explicit logarithmic action
-/

section d3frame

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
variable (U : Sq K r) (hU : IsUnit U)

def domain := (standard r).comap (U.vecMulLinear.restrictScalars O)
def lift : Row O r →ₗ[O] Row K r := ((right U hU).symm.toLinearMap.restrictScalars O).comp (embed r)

theorem cancel (x : Row O r) : (right U hU) (lift U hU x) = embed r x :=
  LinearEquiv.apply_symm_apply _ _

theorem lift_range : (lift U hU).range = domain U := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,(cancel U hU y).symm⟩
  rintro ⟨y,hy⟩
  exact ⟨y,(right U hU).injective ((cancel U hU y).trans hy)⟩

def coordinates : Row O r ≃ₗ[O] domain U :=
  (LinearEquiv.ofInjective (lift U hU) ((right U hU).symm.injective.comp (injective _))).trans
    (LinearEquiv.ofEq _ _ (lift_range U hU))

theorem coordinates_apply (x : Row O r) : ((coordinates U hU x).val) ᵥ* U = embed r x := cancel U hU x

def basis : Module.Basis (Fin r) O (domain U) := (Pi.basisFun O (Fin r)).map (coordinates U hU)

theorem basis_apply (i : Fin r) : (basis U hU i).val = U⁻¹ i := by
  rw [basis,Module.Basis.map_apply,Pi.basisFun_apply]
  change embed r (Pi.single i 1) ᵥ* U⁻¹ = _
  have he : embed r (Pi.single i 1)=Pi.single i 1 := by
    ext j
    change inc _ = _
    simp [Pi.single_apply]
  rw [he,single_vecMul,one_smul]
  rfl

theorem domain_full : Nearby.Full X (domain U) := by
  intro x
  obtain ⟨n,hn⟩ := full _ (x ᵥ* U)
  refine ⟨n,?_⟩
  change (U.vecMulLinear.restrictScalars O) (_ • x) ∈ standard r
  rw [map_smul]
  exact hn

variable {U} {A : Sq K r} {H : Sq O r} (h : Horizontal A (H.map inc) U)
include h hU
theorem lift_rule (x : Row O r) : (connection A).op (lift U hU x) = lift U hU (action H x) := by
  apply (right U hU).injective
  have hh : Semiconj (right U hU) (connection A).op (connection (H.map inc)).op := h.commutes
  rw [hh,cancel,cancel,acts]

theorem domain_normal {S : Set ℚ} (hs : Labels S (H.map origin)) : Normal (connection A) S (domain U) := by
  let f := U⁻¹.vecMulLinear.restrictScalars O
  have he : (standard r).map f = domain U := by
    rw [←lift_range _ hU,standard,←LinearMap.range_comp]
    rfl
  have hh : Semiconj f (connection (H.map inc)).op (connection A).op := (h.inv hU).commutes
  have ht := (normal_iff H S).mpr hs
  refine ⟨he ▸ ht.finite.map f,domain_full _,?_⟩
  rw [←he]
  exact ht.tame.push rfl hh

theorem normalized {S : Set ℚ} (hs : Labels S (H.map origin)) (hd : Separate S) (P : Submodule O (Row K r)) :
    Normal (connection A) S P ↔ P = domain U := by
  have hg := domain_normal hU h hs
  exact ⟨fun hp=>hp.unique hg hd (Nearby.punctured prime.ne_zero).1,fun he=>he.symm ▸ hg⟩

end d3frame

end
end SharpPeriods.BoundaryLattice
