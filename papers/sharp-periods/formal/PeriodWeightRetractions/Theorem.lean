module

public import PeriodWeightRetractions.Dimension
public import PeriodWeightRetractions.Relative
public import PeriodWeightRetractions.Continuity

@[expose] public section

/-!
# Rigidity, specialization and relative monodromy for split weight filtrations
-/

noncomputable section

namespace SharpPeriods.WeightRetractions

open Function Filter Set DeligneGeometry
open scoped Classical Topology
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

open Module (finrank)
open BoundarySpaces (Realizes Sub Family StableDimension)
open CurveTest.DiscGerm (K)
open BoundaryLattice (place)
open scoped CurveTest CurveTest.DiscGerm
structure Claims : Prop where
  rigid : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (M : Mixed L) (k : ℤ),
    Split M (M.W k) → ∃! f,Good M (M.W k) f
  horizontal : ∀ {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [Nonempty X] {r : ℕ} {L : Set (Hodge.Vec r)} {F : X → ℤ → Sub ℂ r} {A : Sub ℂ r},
    Hodge.Full L → (∀x,∃! f,Preserves L (F x) A f) →
    (∀p,Bundle (fun x => F x p)) → ∃! f,∀x,Preserves L (F x) A f
  ranks : ∀ {r : ℕ} {L : Sub K r} {F : Family r} {C : Sub ℂ r} {D : Module.End ℂ (Hodge.Vec r)},
    Realizes L F → Retracts D C → (∀ᶠz in 𝓝[≠] (0:ℂ),MapsTo D (F z) (F z)) →
    StableDimension F (fun _ => C) (place.limit L) C
  relative : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {l : ℕ} {N : Module.End ℂ V}
    {W : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ},AdmissibleWeights.Chain N W c → IsNilpotent N →
    (∀i:Fin l,Commuting N (W i.castSucc)) → ∃ M,RelativeMonodromy.Relative N W c M

theorem verified : Claims where
  rigid M k s := ⟨s.choose,s.choose_spec,fun _ h => h.unique M k s.choose_spec⟩
  horizontal l t a := parallel l t fun f => by
    unfold Keeps
    rw [ofPred_forall]
    exact isClosed_iInter fun p => (a p).closed f
  ranks := fun s h => constant_rank s h
  relative := @relative


end SharpPeriods.WeightRetractions
