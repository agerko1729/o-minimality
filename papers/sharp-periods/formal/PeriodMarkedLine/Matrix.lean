module

public import PeriodMarkedLine.Forms

@[expose] public section

/-!
# Triangular period matrix with no branch choices
-/

noncomputable section

namespace SharpPeriods.MarkedLine

open Set Function CategoryTheory
set_option autoImplicit false

variable {n m : ℕ} (a : Fin n → ℂ) (b : Fin (m+1) → ℂ)

open PathCocycles (Arc)
open PuncturePeriods (Radius turn pole)
variable {a b} (h : Distinct a b)
namespace Cuts
variable {h} (s : Cuts h)
def logs (j : Fin m) (i : Fin n) := PathCocycles.dlog (pole a i) (s.arc (.inl j))

theorem exp_logs (j : Fin m) (i : Fin n) :
    Complex.exp (s.logs j i)=(b j.succ-a i)/(b 0-a i) := by
  have f := PathCocycles.increment_exp ((pole a i).comp (s.arc (.inl j)))
    (fun t => PuncturePeriods.pole_ne a i _)
  change Complex.exp (s.logs j i) = ((s.rays j 1).val-a i)/((s.rays j 0).val-a i) at f
  rw [(s.rays j).source,(s.rays j).target] at f
  exact f

theorem eta_ray (i j : Fin m) : eta h i (s.cycle ℂ (.inl j))=if i=j then 1 else 0 := by
  have q := eta_value h i (s.arc (.inl j)) (s.returns _)
  refine q.trans ?_
  change endpoint h i (s.rays j 1)-endpoint h i (s.rays j 0)=_
  rw [(s.rays j).target,(s.rays j).source,endpoint_eq,endpoint_eq]
  simp [eq_comm]

theorem eta_loop (j : Fin m) (i : Fin n) : eta h j (s.cycle ℂ (.inr i))=0 := by
  refine (eta_value _ _ _ _).trans ?_
  change endpoint _ _ ((s.radius i).loop 1)-endpoint _ _ ((s.radius i).loop 0)=0
  rw [(s.radius i).returns,sub_self]

theorem omega_ray (i : Fin n) (j : Fin m) : omega h i (s.cycle ℂ (.inl j))=s.logs j i :=
  omega_value _ _ _ _

theorem omega_loop (i k : Fin n) : omega h i (s.cycle ℂ (.inr k))=if i=k then turn else 0 :=
  (omega_value _ _ _ _).trans ((s.radius k).value i)

theorem changes (t : Cuts h) (j : Fin m) (i : Fin n) :
    ∃ k : ℤ,s.logs j i=t.logs j i+(k:ℂ)*turn :=
  Complex.exp_eq_exp_iff_exists_int.mp ((s.exp_logs j i).trans (t.exp_logs j i).symm)

end Cuts


end SharpPeriods.MarkedLine
