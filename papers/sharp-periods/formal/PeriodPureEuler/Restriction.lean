module

public import PeriodPureEuler.Exact

@[expose] public section

/-! # Naturality of the exterior Euler sequence on the projective cover. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureEuler
open Koszul DeRham PureTwists
variable {ι : Type} [LinearOrder ι] {S T : Face ι} (h : S ≤ T) (n : ℕ)

abbrev res : U S →ₐ[ℂ] U T := Proj.res ℂ (q ι) h
abbrev onR : R S n →ₗ[ℂ] R T n := Homotopy.pullLinear (res (S:=S) (T:=T) h) n
abbrev onA := Homotopy.pullLinear (widen h) n

theorem widen_X (i : ι) : widen h (X S i) = X T i := incl h _
theorem widen_Z (i : ι) (hi : i∈S.val) : widen h (Z S i hi) = Z T i (h hi) := by
  apply (Proj.unit (q ι) T (h hi)).mul_right_cancel
  change _ * X T i = _ * X T i
  rw [cancel,←widen_X h,←map_mul,cancel,map_one]

theorem passage (x : R S n) : onA h n (inc S n x) = inc T n (onR h n x) := by
  change pull (widen h) n (pull (U S).val n x) = pull (U T).val n (pull (res (S:=S) (T:=T) h) n x)
  rw [←pull_comp,←pull_comp]
  rfl

theorem log_pass (i : ι) (hi : i∈S.val) (x : A S n) :
    onA h (n+1) (logarithm S i hi n x) = logarithm T i (h hi) n (onA h n x) := by
  change pull (widen h) (n+1) _ = _
  rw [log_at,pull_smul,Homotopy.pull_wedge,widen_X,widen_Z]
  rfl

theorem basis_pass (t : Term ι n) : pull (widen h) n (basis S n t) = basis T n t := by
  rw [basis_at,basis_at,dx,pull_symbol]
  exact congrArg (symbol ℂ) (funext fun i => widen_X h (order t i))

variable [Fintype ι]

theorem repr_pass (x : A S n) (t : Term ι n) :
    (basis T n).repr (onA h n x) t = widen h ((basis S n).repr x t) := by
  let v := (basis T n).equivFun.symm (fun i => widen h ((basis S n).repr x i))
  have e (i) : (basis T n).repr v i = widen h ((basis S n).repr x i) :=
    congrFun ((basis T n).equivFun.apply_symm_apply _) i
  rw [←e]
  suffices f : onA h n x=v by rw [f]
  rw [←(basis S n).sum_repr x,←(basis T n).sum_repr v,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change pull (widen h) n _ = _
  rw [pull_smul,basis_pass,e]

theorem widen_mem (x : A S n) (g : x∈ambient S n) : onA h n x ∈ ambient T n := by
  refine (member T _).mpr fun t => ?_
  rw [repr_pass]
  obtain ⟨y,e⟩ := (read S (-n)).surjective ⟨_,(member S _).mp g t⟩
  rw [show (basis S n).repr x t = (read S (-n) y).val from congrArg Subtype.val e.symm,
    ←PureTwists.restrict]
  exact Subtype.prop _

def onH := (onA h n).restrict (widen_mem h n)

theorem up (x : R S n) : onH h n (upper S n x) = upper T n (onR h n x) :=
  Subtype.ext (passage h n x)

theorem down (x : ambient S (n+1)) : lower T n (onH h (n+1) x) = onR h n (lower S n x) := by
  obtain ⟨u,v,e⟩ := decompose S (pivot S) (pivot_mem S) n x
  apply faithful T n
  rw [lower_at,←passage,lower_at]
  change contract T (n+1) (onA h (n+1) x.val) = _
  rw [e,map_add,passage,log_pass,passage,map_add,horizontal,right,zero_add,
    map_add,horizontal,right,zero_add,passage]
end SharpPeriods.PureEuler
