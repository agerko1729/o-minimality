module

public import PeriodBoundaryCover.Theorem
public import PeriodMixedStrictness.Pure

@[expose] public section

/-!
# The sum of positive graded polarizations on the same flags
-/

namespace SharpPeriods.BoundaryTrace

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods Hodge.Decomposition

set_option autoImplicit false

noncomputable section

/-!
## Recovery of pure Hodge summands from the filtration and conjugation
-/

section d38same

open scoped Classical ComplexOrder
variable {V:Type}[AddCommGroup V][Module ℂ V]{n:ℕ}
open MixedStrictness (head)

theorem summand (H:Pure V n)(i:Fin (n+1)):
    H.H i=H.tail i.val ⊓ head H (i.val+1):=by
  have h:H.H i ≤ head H (i.val+1):=le_iSup_of_le i (le_iSup_of_le (Nat.lt_succ_self _) le_rfl)
  have a:H.tail i.val ≤ H.H i ⊔ H.tail (i.val+1):=by
    refine iSup_le fun j=>iSup_le fun e=>?_
    by_cases p:j=i
    · subst j; exact le_sup_left
    have q:j.val≠i.val:=fun e=>p (Fin.ext e)
    exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le (show i.val+1 ≤ j.val by omega) le_rfl))
  refine le_antisymm (le_inf (le_iSup_of_le i (le_iSup_of_le le_rfl le_rfl)) h) ?_
  apply le_trans (inf_le_inf_right _ a)
  rw [sup_inf_assoc_of_le _ h,(MixedStrictness.pure_disjoint H _).eq_bot,sup_bot_eq]

theorem determined (S T:HodgeStructure V n)(c:S.conjugate=T.conjugate)
    (e:∀j≤n+1,S.pure.tail j=T.pure.tail j): S.H=T.H:=by
  funext i
  have a:i.val+1+(n-i.val)=n+1:=by have:=i.isLt;omega
  change S.pure.H i=T.pure.H i
  rw [summand S.pure,summand T.pure,←MixedStrictness.reverse S _ _ a,←MixedStrictness.reverse T _ _ a,
    c,e i.val i.isLt.le,e (n-i.val) (by omega)]

end d38same

/-!
## The sum of positive graded polarizations on the same flags
-/

section d38sum

open scoped Classical ComplexOrder
variable {V:Type}[AddCommGroup V][Module ℂ V]{n:ℕ}

variable {J:Type}[Fintype J][Nonempty J](H:J → HodgeStructure V n)
def Same:= (∀i j,(H i).conjugate=(H j).conjugate) ∧ (∀i j,(H i).H=(H j).H)
variable (h:Same H)
abbrev first : J:=Classical.arbitrary J

def summed:HodgeStructure V n where
  conjugate:=(H first).conjugate
  invol:=(H first).invol
  H:=(H first).H
  spans:=(H first).spans
  conjugation:=(H first).conjugation
  B:=∑i,(H i).B
  real x y:=by
    simp only [LinearMap.sum_apply,star_sum]
    exact Finset.sum_congr rfl fun i _=>by rw [(H i).real,h.1 i first]
  symmetric x y:=by
    simp only [LinearMap.sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>(H i).symmetric x y
  pairs j k p x hx y hy:=by
    simp only [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _=>(H i).pairs _ _ p _ (h.2 first i ▸ hx) _ (h.2 first i ▸ hy)
  positive j x hx e:=by
    simp only [LinearMap.sum_apply,Finset.mul_sum]
    refine Finset.sum_pos (fun i _=>?_) Finset.univ_nonempty
    rw [h.1 first i]
    exact (H i).positive j _ (h.2 first i ▸ hx) e

theorem form (x y:V): (summed H h).B x y=∑i,(H i).B x y:=by simp only [summed,LinearMap.sum_apply]
theorem paired (x y:V): (summed H h).B ((summed H h).conjugate x) y=∑i,(H i).B ((H i).conjugate x) y:=by
  rw [form]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun c:V →ₛₗ[starRingEnd ℂ] V=>(H i).B (c x) y) (h.1 first i)

theorem tail (j:ℕ):(summed H h).pure.tail j=(H first).pure.tail j:=rfl

end d38sum

end
end SharpPeriods.BoundaryTrace
