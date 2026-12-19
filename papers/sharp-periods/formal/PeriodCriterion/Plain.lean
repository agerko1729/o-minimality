module

public import PeriodCriterion.Rank
public import PeriodCriterion.Charges

@[expose] public section

/-!
# Effective and noneffective sharpness before adjoining the exponential
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Extension ContactModel CompactInduction AnnularRecursion

variable {C : Family} {g e : ℕ → ℕ}

/-- The rate is defined also when the input majorants are not computable. -/
def plainRate (g e : ℕ → ℕ) :=
  let E := sourcePower (runningMax e)
  let U := wallTotal (major E id stratumPower)
  let V := Extension.wallRate E U U (tableRate g E)
  Extension.cellRate E V V

theorem plainRate_pr (pg : Primrec g) (pe : Primrec e) : Primrec (plainRate g e) := by
  have p := sourcePower_primrec (runningMax_primrec pe)
  have u := wallTotal_primrec (major_primrec p .id stratumPower_primrec)
  have v := wallRate_primrec p u u (tableRate_pr pg p)
  exact cellRate_primrec p v v

theorem plain (hg : DegreeBound C g) (he : ZeroBound C e) :
    Sharp (Graphs C) (Seed (Graphs C) (ListBlocks C)) (plainRate g e) := by
  have src := estimate he.max
  have hm := sourcePower_mono (max_mono e)
  have hu := wallTotal_mono (major_mono hm monotone_id stratumPower_mono)
  have hw := walls_of_projection_strata src (rank C).projections hm monotone_id stratumPower_mono
  exact Extension.sharp_of_walls src hw (charges hg src hm) hm hu hu (max_mono _)

theorem plain_effective (hg : DegreeBound C g) (he : ZeroBound C e) (pg : Primrec g) (pe : Primrec e) :
    Effective (Graphs C) :=
  ⟨_,_,plainRate_pr pg pe,plain hg he⟩

end SharpPeriods.Criterion
