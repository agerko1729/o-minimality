module

public import PeriodWeightRetractions.Projection
public import PeriodAdmissibleWeights

@[expose] public section

/-!
# A commuting projection at every weight cut eliminates the obstruction to relative monodromy
-/

noncomputable section

namespace SharpPeriods.WeightRetractions

open Function Filter Set DeligneGeometry
open scoped Classical Topology
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]


open RelativeMonodromy (Relative)
variable {l : ℕ} {N : Module.End ℂ V} {W : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ}

def Commuting (N : Module.End ℂ V) (A : Submodule ℂ V) :=
  ∃ f, Retracts f A ∧ Commute f N

theorem relative (h : AdmissibleWeights.Chain N W c) (u : IsNilpotent N)
    (v : ∀i:Fin l,Commuting N (W i.castSucc)) : ∃ M,Relative N W c M := by
  obtain ⟨n,j⟩ := u
  by_contra t
  obtain ⟨i,r,x,_,_,_,s,d⟩ := (AdmissibleWeights.obstruction h j).mp t
  obtain ⟨f,a,b⟩ := v i
  apply d
  apply Submodule.mem_sup_right
  refine ⟨f x,a.hits x,?_⟩
  exact (congrArg (fun y : Module.End ℂ V => y x) (b.pow_right r).eq.symm).trans (a.fixes _ s)


end SharpPeriods.WeightRetractions
