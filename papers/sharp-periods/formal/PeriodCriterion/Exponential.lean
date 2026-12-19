module

public import SharpPfaffian.Geometry.Step

@[expose] public section

/-!
# Unrestricted exponentiation as an independent scalar extension
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Triangular Extension

variable {A : Assignment}

inductive Exponential (F : ℕ) : Assignment where
  | graph : Exponential F 2 expGraph F 1

theorem exp_scalar : ScalarGraphs A 2 expGraph 3 1 := by
  let f : RealSpace 1 → ℝ := fun x => Real.exp (x 0)
  let q : RealSpace 2 → ℝ := fun x => x 1
  have he : sectionGraph univ f = expGraph := by
    ext x
    change True ∧ x 1 = Real.exp (x 0) ↔ x 1 = Real.exp (x 0)
    simp only [true_and]
  have hq : Cost A 3 (sectionGraph univ q) 3 1 := by
    let p : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 1
    have hp : p.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    have h : sectionGraph univ q = zeros p := by
      ext x
      change True ∧ x 2 = x 1 ↔ MvPolynomial.eval x p = 0
      simp only [true_and,p,MvPolynomial.eval_sub,MvPolynomial.eval_X,sub_eq_zero]
    rw [h]
    exact (Cost.poly _).enlarge le_rfl hp
  have hU : Cost A 1 univ 3 1 := by
    have h : zeros (0 : MvPolynomial (Fin 1) ℝ) = univ := by ext; simp [zeros]
    rw [← h]
    exact (Cost.poly _).enlarge (by omega) (by simp)
  have h : Scalar A univ f (fun _ => univ) (fun _ => q) 3 1 := by
    refine ⟨by omega,by omega,isOpen_univ,fun x _ => ?_,hU,fun _ => hq,fun _ => subset_univ _,?_⟩
    · unfold f
      fun_prop
    intro x _ w
    let p : RealSpace 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hd := (p.hasFDerivAt (x := x)).exp
    change HasFDerivAt f _ x at hd
    rw [hd.fderiv,Fin.sum_univ_one]
    change Real.exp (x 0) * w 0 = (Fin.snoc x (f x) : RealSpace 2) (Fin.last 1) * w 0
    simp only [Fin.snoc_last,f]
  exact he ▸ ScalarGraphs.graph h

theorem exp_extend {L : Assignment} {H : ℕ → ℕ} (h : Sharp L A H) :
    ∃ B J, Sharp (adjoin A (Exponential 3)) B J ∧ (Primrec H → Primrec J) := by
  obtain ⟨s,hs⟩ := scalar_schedule
  have ht : ∀ n X F D, Exponential 3 n X F D → ScalarGraphs A n X F D :=
    fun _ _ _ _ hx => by cases hx; exact exp_scalar
  exact ⟨_,s.next H,(hs L A _ H h ht).sharp,s.next_primrec⟩

end SharpPeriods.Criterion
