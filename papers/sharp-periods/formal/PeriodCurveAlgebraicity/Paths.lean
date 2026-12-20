module

public import PeriodCurveAlgebraicity.Projection

@[expose] public section

/-!
# Polynomial dependence on the real simplex coordinate
-/

noncomputable section

namespace SharpPeriods.CurveAlgebraicity

open Set Function Filter
open SharpLN.LN AlgebraicBundleSheet Cycles Cycles.Chains Volumes Boxes Charts
open scoped BigOperators Classical Topology
set_option autoImplicit false

variable {m : ℕ} {X : Type} [TopologicalSpace X] {f : C(X,RealSpace m)} {σ : Simp X 1}
def parameter (x : Delta 1) : ℝ := (exit x).val 0
theorem separates : Injective parameter := by
  intro x y a
  apply (chart 1).symm.injective
  apply Subtype.ext
  exact funext fun i => by cases Subsingleton.elim i 0;exact a

theorem component (s : σ∈tame f 1) (j:Fin m) :
    ∃p:RPoly 2,p≠0 ∧ ∀x,MvPolynomial.eval ![parameter x,f (σ x) j] p=0 := by
  let U := mapGraph (simplex 1) (sample (f.comp σ))
  let i := Fin.castAdd m (0:Fin 1)
  let k := Fin.natAdd 1 j
  have t : ∀x∈U,∀y∈U,x i=y i → x k=y k := by
    intro x hx y hy e
    have h : initial x=initial y := funext fun l => by cases Subsingleton.elim l 0;exact e
    have v : k=SharpLN.Formula.rightIndex (Nat.le_add_left m 1) j := by
      apply Fin.ext; simp [k,SharpLN.Formula.rightIndex]
    rw [v]; change suffix x j=suffix y j
    rw [hx.2,hy.2,h]
  obtain ⟨p,b,u⟩ := relation U i k s t
  refine ⟨p,b,fun x => ?_⟩
  let y := Fin.append (exit x).val (f (σ x))
  have h : y∈U := by
    change initial y∈simplex 1 ∧ suffix y=sample (f.comp σ) (initial y)
    rw [initial_append,suffix_append,sample,asDelta_mem (exit x).prop,
      show enter (exit x)=x from (chart 1).right_inv x]
    exact ⟨(exit x).prop,rfl⟩
  simpa [y,k,i,parameter] using u y h


end SharpPeriods.CurveAlgebraicity
