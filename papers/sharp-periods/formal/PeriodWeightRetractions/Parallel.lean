module

public import PeriodWeightRetractions.Identify
public import PeriodWeightRetractions.Countable

@[expose] public section

/-!
# Pointwise unique rational retractions in a continuous family are constant
-/

noncomputable section

namespace SharpPeriods.WeightRetractions

open Function Filter Set DeligneGeometry
open scoped Classical Topology
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]


open SaitoExact (RationalMap)
variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [LocallyConnectedSpace X] [PreconnectedSpace X] [Nonempty X]
  {L : Set V} {F : X → ℤ → Submodule ℂ V} {A : Submodule ℂ V}

theorem parallel (b : Hodge.Full L) (t : ∀ x,∃! f,Preserves L (F x) A f)
    (s : ∀ f,IsClosed {x | Keeps f (F x)}) : ∃! f,∀x,Preserves L (F x) A f := by
  let C := {f : Module.End ℂ V | RationalMap f L L}
  have : Countable C := operators b
  choose f h u using t
  let e : X → C := fun x => ⟨f x,(h x).2.1⟩
  have w (k : C) : IsClosed {x | e x=k} := by
    by_cases i : Retracts k.val A
    · have a : {x | e x=k}={x | Keeps k.val (F x)} := by
        ext x
        exact ⟨fun v => (show f x=k.val from congrArg Subtype.val v) ▸ (h x).2.2,
          fun v => Subtype.ext (u _ _ ⟨i,k.prop,v⟩).symm⟩
      rw [a];exact s _
    have a : {x | e x=k}=∅ := eq_empty_iff_forall_notMem.mpr fun x v =>
      i ((show f x=k.val from congrArg Subtype.val v) ▸ (h x).1)
    rw [a];exact isClosed_empty
  let y : X := Classical.arbitrary _
  refine ⟨f y,fun x => ?_,fun f' b' => u y f' (b' y)⟩
  have v : f x=f y := congrArg Subtype.val (constant e w x y)
  rw [←v];exact h x


end SharpPeriods.WeightRetractions
