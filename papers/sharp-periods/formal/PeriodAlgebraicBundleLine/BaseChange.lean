module

public import PeriodAlgebraicBundleLine.Frame
public import PeriodAlgebraicBundleLine.Away

@[expose] public section

/-! # Base change along a regular coordinate on cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleForms
variable {K R I : Type} [Field K] [CommRing R] [Algebra K R]
namespace Map
variable {l m n : ℕ} {C : Complex K n} {D : Complex K m} {E : Complex K l}
    (p : Map C D) (q : Map D E)
theorem middle (hf : Injective p.f) (hg : Surjective q.f) (h : p.f.range = q.f.ker) :
    p.h.range = q.h.ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := C.onto x
    change q.h (p.h (C.cls z)) = 0
    have e : q.z (p.z z) = 0 := Subtype.ext (h.le ⟨_,rfl⟩)
    rw [cls,cls,e,map_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := D.onto x
  obtain ⟨w,hw⟩ := (E.exact (q.z z)).mp hx
  obtain ⟨y,rfl⟩ := hg w
  change E.d (q.f y) = q.f z.val at hw
  have ht : z.val-D.d y ∈ q.f.ker := by
    change q.f (z.val - D.d y)=0
    rw [map_sub,← q.chain,hw,sub_self]
  obtain ⟨v,hv⟩ := h.ge ht
  have hd : C.d v = 0 := hf (by
    rw [← p.chain,hv,map_sub,D.square,sub_zero,map_zero]
    exact z.property)
  refine ⟨C.cls ⟨v,hd⟩, (D.equality _ _).mpr ⟨-y,?_⟩⟩
  change D.d (-y) = p.f v - z.val
  rw [map_neg,hv]; abel

theorem right (hf : Injective p.f) (hg : Surjective q.f) (h : p.f.range = q.f.ker)
    (hi : Injective p.h) : Surjective q.h := by
  intro x
  obtain ⟨z,rfl⟩ := E.onto x
  obtain ⟨w,hw⟩ := hg z.val
  obtain ⟨u,hu⟩ := h.ge (show D.d w ∈ q.f.ker by
    change q.f (D.d w) = 0
    rw [← q.chain,hw]
    exact z.property)
  let v : C.Z := ⟨u,hf (by rw [← p.chain,hu,D.square,map_zero])⟩
  have he : C.cls v = 0 := hi (by rw [cls,map_zero]; exact (D.exact _).mpr ⟨w,hu.symm⟩)
  obtain ⟨y,hy⟩ := (C.exact v).mp he
  change C.d y = u at hy
  have ht : q.f (p.f y) = 0 := h.le ⟨_,rfl⟩
  have hc : D.d (w - p.f y) = 0 := by rw [map_sub,p.chain,hy,hu,sub_self]
  refine ⟨D.cls ⟨_,hc⟩,congrArg E.cls (Subtype.ext ?_)⟩
  change q.f (w-p.f y) = _
  rw [map_sub,hw,ht,sub_zero]
end Map

namespace Forms
variable (X : Coframe.Coordinates K R (Option I))
def mul (a : R) (h : ∀ i, (X.frame (some i)).op a = 0) : Map (vertical X) (vertical X) where
  f := AlgebraicBundleGrowth.Polynomials.mult (M := Alt.Space I R) K a
  chain := constant X a h

def poly (p : Polynomial K) := Polynomial.aeval (X.x none) p

theorem diff (p : Polynomial K) (i : Option I) :
    (X.frame i).op (poly X p) = (if i=none then 1 else 0) * poly X p.derivative := by
  unfold poly
  induction p using Polynomial.induction_on with
  | C a => simp [X.base]
  | add p q h k => rw [map_add,map_add,h,k,map_add,map_add,mul_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one]
    generalize Polynomial.C a * Polynomial.X^n = u at *
    rw [map_mul,Polynomial.aeval_X,(X.frame _).product,ih,X.dual,map_add,map_mul,Polynomial.aeval_X]
    cases i <;> simp

theorem invariant (p : Polynomial K) (i : I) : (X.frame (some i)).op (poly X p) = 0 := by
  simp [diff]

def weigh (p : Polynomial K) := mul X (poly X p) (invariant X p)

theorem apply_poly (p : Polynomial K) (v : (vertical X).Z) :
    Line.ev (vertical X).op p ((vertical X).cls v) = (vertical X).cls ((weigh X p).z v) := by
  let C := vertical X
  have e (v : C.Z) : C.op.x 0 (C.cls v) = C.cls (C.zops.x 0 v) := C.act (.inl 0) v
  unfold Line.ev
  induction p using Polynomial.induction_on generalizing v with
  | C a =>
    rw [Polynomial.aeval_C]
    change a • C.cls v = _
    rw [← map_smul]
    refine congrArg C.cls (Subtype.ext ?_)
    change a • (show Alt.Space I R from v.val) = poly X (Polynomial.C a) • (show Alt.Space I R from v.val)
    rw [poly,Polynomial.aeval_C,IsScalarTower.algebraMap_smul]
  | add p q h k =>
    rw [map_add,LinearMap.add_apply,h,k,← map_add]
    refine congrArg C.cls (Subtype.ext ?_)
    let w : Alt.Space I R := v.val
    change poly X p • w + poly X q • w = poly X (p+q) • w
    rw [← add_smul,poly,poly,poly,map_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ Polynomial.X,map_mul,Module.End.mul_apply,Polynomial.aeval_X,ih,e]
    refine congrArg C.cls (Subtype.ext ?_)
    let w : Alt.Space I R := v.val
    change X.x none • (poly X _ • w) = poly X (Polynomial.X * _) • w
    simp only [← mul_smul,poly,map_mul,Polynomial.aeval_X]

theorem weigh_eq (p : Polynomial K) : (weigh X p).h = Line.ev (vertical X).op p := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨v,rfl⟩ := (vertical X).onto x
  exact (apply_poly X p v).symm
end Forms

end SharpPeriods.AlgebraicBundleLine


end

/-! ## A finite algebraic basis for the de Rham cohomology of every good fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleForms
namespace Sheet
variable {K R I : Type} [Field K] [CommRing R] [Algebra K R] (X : Sheet K R (Option I)) (a : K)
def restrict : Map X.complex (Forms.total (X.fiber a).frame) where
  f := Forms.lift (I := I) (X.cut a).toLinearMap
  chain v := Forms.chain (Forms.directions X.frame) (X.slice a).frame (X.cut a).toLinearMap
    (X.tangent_apply a) v
def times := Forms.weigh X.frame (Line.param a)
theorem times_eq : Forms.poly X.frame (Line.param a) = X.param a := by
  rw [Forms.poly,Line.param,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]; rfl

theorem times_apply (v : Alt.Space I R) : (X.times a).f v = X.param a • v :=
  congrArg (fun z : R => z • v) (X.times_eq a)
theorem restrict_surj : Surjective (X.restrict a).f := Forms.onto (I := I) (X.cut_onto a)

variable [CharZero K]
theorem cancel : Injective (fun x : R => X.param a * x) := by
  intro x y e
  exact sub_eq_zero.mp (X.param_regular a _ (by rw [mul_sub,sub_eq_zero]; exact e))

theorem times_injective : Injective (X.times a).f := by
  show Injective (fun v : Alt.Space I R => (X.times a).f v)
  intro u v eq
  change (X.times a).f u = (X.times a).f v at eq
  rw [times_apply,times_apply] at eq
  exact Subtype.ext <| funext fun t => X.cancel a (congrArg (fun w : Alt.Space I R => w.val t) eq)

theorem exact : (X.times a).f.range = (X.restrict a).f.ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    change (X.restrict a).f ((X.times a).f v) = 0
    rw [X.times_apply a (show Alt.Space I R from v)]
    exact Subtype.ext <| funext fun _ => (X.cut_zero a).mpr (dvd_mul_right _ _)
  intro w hi
  let v : Alt.Space I R := w
  have h (t) : X.param a ∣ v.val t := (X.cut_zero a).mp
    (congrArg (fun u : Alt.Space I (X.Fiber a) => u.val t) hi)
  choose f hf using h
  have skew : Cartan.Skew f := by
    intro u z i j
    apply X.cancel a
    change X.param a * _ = X.param a * (-_)
    rw [mul_neg,← hf,← hf]
    exact v.property _ _ _ _
  let y : Alt.Space I R := ⟨f,skew⟩
  exact ⟨y,(X.times_apply a y).trans (Subtype.ext <| funext fun t => (hf t).symm)⟩

theorem cohomology : (Line.ev X.complex.op (Line.param a)).range = (X.restrict a).h.ker := by
  rw [← Forms.weigh_eq]
  exact (X.times a).middle (X.restrict a) (X.times_injective a) (X.restrict_surj a) (X.exact a)

variable (B : X.Frame) (ha : B.p.eval a ≠ 0)
include ha in
theorem cohomology_onto : Surjective (X.restrict a).h :=
  (X.times a).right (X.restrict a) (X.times_injective a) (X.restrict_surj a) (X.exact a)
    (by rw [times,Forms.weigh_eq]; exact B.injective ha)

def basis := B.basis ha (X.restrict a).h (X.cohomology a) (X.cohomology_onto a B ha)

theorem basis_apply (i : Fin B.rank) : X.basis a B ha i = (X.restrict a).h (B.v i) := by
  unfold basis Line.Frame.basis
  rw [Module.Basis.mk_apply]

end Sheet

end SharpPeriods.AlgebraicBundleLine
