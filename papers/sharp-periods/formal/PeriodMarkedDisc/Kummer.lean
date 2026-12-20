module

public import PeriodMarkedDisc.Limit

@[expose] public section

/-!
# A nonsplit boundary at a collision of a pole and a mark
-/

noncomputable section

namespace SharpPeriods.MarkedDisc

open Set Function Filter MarkedLine MarkedMotion
open RelativeBetti.Monodromy (left punctured parameter translate Lifted periodic)
open scoped Topology
set_option autoImplicit false


namespace Kummer
abbrev Base := punctured 0

theorem different (z : Base) : z.val≠1 := by
  intro e
  have h := z.property.2
  rw [e,norm_one,Real.exp_zero] at h
  exact lt_irrefl _ h

def family : Family Base 1 1 where
  a _ _ := 0
  b z := ![1,z.val]
  poles _ := continuous_const
  marks j := by fin_cases j <;> first | exact continuous_const | exact continuous_subtype_val
  distinct z := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact ((different z) h).elim | exact ((different z) h.symm).elim
    intro j _
    fin_cases j
    · exact one_ne_zero
    exact z.property.1

def ratios : Data 1 1 := fun _ _ z => z
def parts : Parts ratios := fun _ _ => ⟨1,fun _ => 0,analyticAt_const,.of_forall (by simp [ratios])⟩
theorem valid : parts.Valid 0 := fun _ _ _ => ⟨analyticAt_const,by simp [parts,ratios]⟩
theorem reads : Reads family (ContinuousMap.id Base) ratios := by
  intro z i j
  fin_cases j
  change (z.val-0)/(1-0)=z.val
  simp

abbrev loop (w : left 0) := (AdmissibleBetti.turn w).map (ContinuousMap.id Base).continuous

theorem period (w : left 0) : family.period (loop w) 0 0=Exponential.turn := by
  rw [around family _ parts valid reads w]
  simp [parts,Parts.order]

theorem nonsplit (w : left 0) (d : ℕ) (hd : d≠0) :
    ¬ RelativeMonodromy.Split (AdmissibleLog.normalized 2 1 ((MarkedWeights.T family (loop w))^d))
      (MarkedWeights.W family (parameter 0 w)) := by
  refine (MarkedWeights.result family _ (loop w)).nonsplit d hd ?_
  intro h
  exact PuncturePeriods.turn_ne ((period w).symm.trans (congrFun (congrFun h 0) 0))

end Kummer


end SharpPeriods.MarkedDisc
