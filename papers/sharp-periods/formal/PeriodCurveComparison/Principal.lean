module

public import PeriodCurveComparison.Denominator
public import PeriodCurveComparison.Triangular
public import PeriodCurveComparison.Matching
public import PeriodDescent.Realization

@[expose] public section

/-!
# The principal-open nilpotence criterion for the analytic matrix
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open Horizontal.Principal Descent SharpPeriods.Lattice
variable {s : Finset ℂ} {r : ℕ}

variable {A : ℂ → Mat r}

theorem Nilpotent.principal (h : Nilpotent s A) :
    ∃ (P : Boxes.CPoly 1) (C : Horizontal.Ordinary.Numerators 1 r),
      P ≠ 0 ∧ (∀ x, MvPolynomial.eval x P ≠ 0 ↔ x 0 ∈ line s) ∧
      (system (open_line s) h.hol).OnPrincipal P C ∧ Nonempty (NilModel P C) := by
  obtain ⟨Y,hy,hh⟩ := show ∃ Y, Represented s A Y ∧ Mixed.Global (connection Y) from h
  obtain ⟨q,p,hq,hp,he⟩ := common (fun a : Fin r × Fin r => fun z => A z a.1 a.2)
    (fun a => Y a.1 a.2) (fun a => hy a.1 a.2)
  let P := multi q
  let C : Horizontal.Ordinary.Numerators 1 r := fun _ i j => multi (p (i,j))
  have ht (x) : MvPolynomial.eval x P ≠ 0 ↔ x 0 ∈ line s := by rw [eval_multi]; exact hq _
  have hn : P ≠ 0 := by
    obtain ⟨z,hz⟩ := s.exists_notMem
    exact fun e => (ht (point z)).mpr hz (by rw [e,map_zero])
  let E := LinearEquiv.refl L (Fin r → L)
  have hm : Realization (connection Y) E P C := by
    refine ⟨hn,?_⟩
    rw [matrix]
    funext i j k
    change algebraMap (Boxes.CPoly 1) L (multi (p (j,k))) / algebraMap (Boxes.CPoly 1) L (multi q) = Y j k
    rw [lift_multi,lift_multi,he (j,k)]
  refine ⟨P,C,hn,ht,⟨fun x hx => (ht x).mp hx,?_⟩,hm.nilModel (hh.arithmetic one lifts E)⟩
  intro x hx _ i j
  change A (x 0) i j = MvPolynomial.eval x (multi (p (i,j))) / MvPolynomial.eval x (multi q)
  rw [eval_multi,eval_multi]
  exact hp (i,j) _ ((ht x).mp hx)

end SharpPeriods.CurveComparison
