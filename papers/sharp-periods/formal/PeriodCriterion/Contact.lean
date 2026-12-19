module

public import PeriodCriterion.Rows

@[expose] public section

/-!
# Polynomial contact tests and their error off the graph
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation SmoothSA Filter Set

open scoped Topology
variable {n k : ℕ}

namespace Entry
variable (A : Entry n k)

def contact (i : Fin k) :
    ContactRow A.tube A.defect (fun y => A.defect y (Fin.natAdd n i)) (A.degree+1) where
  row := A.row i
  test := A.test i
  pol hX hV :=
    ((polynomial_preimage A.den_cost hX).mul (hV _)).sub
      (BExpr.sum (fun j => (polynomial_preimage (A.num_cost i j) hX).mul (hV _)))
  ker x hx v := by
    have hn := ((A.tube_iff x).mp hx).2
    rw [← A.row_eq hn,mul_eq_zero]
    simp only [hn,false_or]
  smooth _ hx := contDiffAt_pi.mp (A.defect_smooth hx) _
  cont _ hx := (A.row_smooth ((A.tube_iff _).mp hx).2 i).continuousAt
  error x hx hz := by
    have hpx : A.reset x = x := (sub_eq_zero.mp hz).symm
    obtain ⟨M,V,hV,hl⟩ := (A.row_smooth ((A.tube_iff x).mp hx).2 i).exists_lipschitzOnWith
    have ht : Tendsto A.reset (𝓝 x) (𝓝 x) := by simpa only [hpx] using (A.reset_cont hx).tendsto
    have ho : IsOpen A.tube := isOpen_lt continuous_const A.levels.continuous
    refine ⟨M,M.property,?_⟩
    filter_upwards [ho.mem_nhds hx,hV,ht.eventually hV] with y hy hy' hy''
    rw [A.row_deriv hy i]
    simpa only [dist_eq_norm,defect,norm_sub_rev y] using hl.dist_le_mul _ hy'' _ hy'

theorem model : Nonempty (ContactModel A.tube A.param.graph (A.degree+1)) := by
  have h : ∀ i, Nonempty (ContactRow A.tube A.defect (fun y => A.defect y i) (A.degree+1)) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simp only [defect_left]
      exact ContactRow.polynomial (BExpr.const (d := A.degree) 0)
    · exact ⟨A.contact i⟩
  exact ⟨⟨A.defect,fun _ hz => A.exact_graph hz,fun i => (h i).some⟩⟩

end Entry

theorem model {m b f d : ℕ} {C : Family} {W H : Set (RealSpace m)}
    (h : BlockProduct (ListBlocks C) m W H b f d) : Nonempty (ContactModel W H (f+1)) := by
  induction h with
  | free m => exact ⟨(ContactModel.free m).mono (by omega)⟩
  | block h =>
    cases h with
    | graph A _ => exact ⟨A.model.some.mono (by unfold Entry.blockFormat Entry.width; omega)⟩
  | prod _ _ ih ih' =>
    exact ⟨(ih.some.mono (Nat.succ_le_succ (le_max_left _ _))).product
      (ih'.some.mono (Nat.succ_le_succ (le_max_right _ _)))⟩

end SharpPeriods.Criterion
