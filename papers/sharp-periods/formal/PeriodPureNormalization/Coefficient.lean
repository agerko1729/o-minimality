module

public import PeriodPureNormalization.Homogeneous

@[expose] public section

/-! # Leading coefficient of a homogeneous form evaluated along a line -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureNormalization
open MvPolynomial
variable {I R A:Type} [Fintype I] [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] {d:ℕ}

section Bound

variable {B:Type} [CommRing B]
structure Bound (n:ℕ) (f:Polynomial B) (r:B) : Prop where
  deg : f.natDegree≤n
  top : f.coeff n=r

open Polynomial
namespace Bound
variable {n k:ℕ} {f g:Polynomial B} {x y:B}

theorem sum (h:Bound n f x) (s:Bound n g y):Bound n (f+g) (x+y):=
  ⟨(natDegree_add_le _ _).trans (max_le h.deg s.deg),by rw [Polynomial.coeff_add,h.top,s.top]⟩

theorem mul (h:Bound n f x) (s:Bound k g y):Bound (n+k) (f*g) (x*y):=
  ⟨natDegree_mul_le.trans (add_le_add h.deg s.deg),by rw [coeff_mul_add_eq_of_natDegree_le h.deg s.deg,h.top,s.top]⟩

theorem power (h:Bound 1 f x) (n:ℕ):Bound n (f^n) (x^n):=by
  induction n with
  | zero=>constructor <;>simp
  | succ n ih=>rw [pow_succ,pow_succ];exact ih.mul h

theorem constant (x:B):Bound 0 (Polynomial.C x) x:=by constructor <;>simp

theorem line (a b:B):Bound 1 (Polynomial.C a+Polynomial.C b*Polynomial.X) b:=by
  have c:Bound 1 (Polynomial.C a) 0:=by constructor <;>simp
  have d:Bound 1 (Polynomial.X:Polynomial B) 1:=⟨natDegree_X_le,by simp⟩
  simpa only [zero_add,mul_one] using c.sum ((constant b).mul d)

variable {J:Type} (s:Finset J) (f:J→Polynomial B) (v:J→B)

theorem adds (h:∀j∈s,Bound n (f j) (v j)):Bound n (∑j∈s,f j) (∑j∈s,v j):=by
  induction s using Finset.induction_on with
  | empty=>constructor <;>simp
  | insert j s e t=>
    rw [Finset.sum_insert e,Finset.sum_insert e]
    exact (h j (Finset.mem_insert_self ..)).sum (t (fun i k=>h i (Finset.mem_insert_of_mem k)))

theorem products (l:J→ℕ) (h:∀j,Bound (l j) (f j) (v j)):Bound (∑j∈s,l j) (∏j∈s,f j) (∏j∈s,v j):=by
  induction s using Finset.induction_on with
  | empty=>constructor <;>simp
  | insert j s e t=>
    rw [Finset.sum_insert e,Finset.prod_insert e,Finset.prod_insert e]
    exact (h j).mul t

end Bound
end Bound

def parameter (w v:I→A):I→Polynomial A:=fun i=>Polynomial.C (w i)+Polynomial.C (v i)*Polynomial.X

theorem leading (w v:I→A) {F:Poly I} (h:F.IsHomogeneous d) : Bound d (aeval (parameter w v) F) (aeval v F):=by
  rw [terms,terms]
  refine Bound.adds _ _ _ fun j hj=>?_
  have e:=Bound.products Finset.univ _ _ j (fun i=>(Bound.line (w i) (v i)).power (j i))
  rw [total h hj] at e
  have u:=(Bound.constant (algebraMap ℂ A (F.coeff j))).mul e
  rw [zero_add] at u
  exact u

end SharpPeriods.PureNormalization
