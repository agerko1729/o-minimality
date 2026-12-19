module

public import PeriodEtale.Covering

@[expose] public section

/-!
# Horizontal transport of one value to a whole contracted set
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter

open scoped Topology
variable {X V T Z : Type} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace Z]

namespace Atlas
variable {S : Atlas X V} {p : T → X} {v w : T → V}

theorem Along.comp (hw : S.Along p w) {g : Z → T} (hg : Continuous g) :
    S.Along (p ∘ g) (w ∘ g) := by
  intro z
  obtain ⟨i,c,hi,h⟩ := hw (g z)
  exact ⟨i,c,hi,hg.continuousAt.eventually h⟩

theorem Along.unique [PreconnectedSpace T] (hp : Continuous p) (hv : S.Along p v) (hw : S.Along p w)
    (z : T) (hz : v z = w z) : v = w := by
  have he := S.covering.eq_of_comp_eq ((S.along_iff hp).mp hv) ((S.along_iff hp).mp hw)
    rfl z (Total.ext rfl hz)
  exact funext fun t => congrArg Total.value (congrFun he t)

theorem Along.continuous [TopologicalSpace V]
    (hs : ∀ i c, ContinuousOn (fun x => S.frame i x c) (S.U i))
    (hp : Continuous p) (hw : S.Along p w) : Continuous w := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨i,c,hi,h⟩ := hw z
  exact (((hs i c _ hi).continuousAt ((S.isOpen i).mem_nhds hi)).comp hp.continuousAt).congr_of_eventuallyEq h

/-- A contraction through the base, fixed at the chosen point, suffices.
The intermediate points need not belong to the parameter set. -/
theorem extend (S : Atlas X V) (x : T) (v : V) (F : C(unitInterval × T, X))
    (ha : ∀ y, F (0,y) = p x) (hb : ∀ y, F (1,y) = p y) (hc : ∀ t, F (t,x) = p x) :
    ∃ w : T → V, S.Along p w ∧ w x = v := by
  let g : C(T,S.Total) := ContinuousMap.const T ⟨p x,v⟩
  have hz : ∀ y, F (0,y) = S.proj (g y) := ha
  let L := S.covering.liftHomotopy F g hz
  have he (y) : (L y).point = F y := congrFun (S.covering.liftHomotopy_lifts F g hz) y
  have hp : Continuous p := by
    rw [← funext hb]
    exact F.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun y => (L (1,y)).value,(S.along_iff hp).mpr ?_,?_⟩
  · have h : (fun y : T => (⟨p y,(L (1,y)).value⟩ : S.Total)) = fun y => L (1,y) :=
      funext fun y => Total.ext ((he _).trans (hb y)).symm rfl
    rw [h]
    exact L.continuous.comp (continuous_const.prodMk continuous_id)
  · have hh : L (1,x) = L (0,x) :=
      S.covering.const_of_comp (L.continuous.comp (continuous_id.prodMk continuous_const))
        (fun s t => ((he (s,x)).trans (hc s)).trans ((he (t,x)).trans (hc t)).symm) 1 0
    exact congrArg Total.value (hh.trans (S.covering.liftHomotopy_zero F g hz x))

end Atlas

end SharpPeriods.Etale
