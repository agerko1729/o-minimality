module

public import Speissegger.COne.Depth
public import Speissegger.Recovery.GlobalWitness

@[expose] public section

/-!
# First returns and arbitrary interior marks

The trajectory witnesses are sound even for disconnected
sections. They are complete uniformly at every parameter
with a preconnected section.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.COne

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Set Atom} {V : A × Plane → Plane} {H W : Set (A × Plane)}

theorem witnessed_complete (ht : Tests L) (hv : DefMap L univ V)
    (ha : ∀ a, Regular (fun z => V (a,z))) (hw : Definable L W) :
    ∃ k, ∀ (H : Set (A × Plane)) (a : A) (x y z : Plane),
      IsPreconnected (sliceAt W a) → Disjoint (sliceAt H a) (sliceAt W a) →
      (a,x) ∈ W → (a,y) ∈ W →
      Marked (fun w => V (a,w)) (sliceAt H a) x y z → ((a,x,y),z) ∈ Recovery.witnessed V H k := by
  obtain ⟨k,hk⟩ := first_depth ht hv ha hw
  refine ⟨k,fun H a x y z hc hd hx hy hm => ?_⟩
  have hdepth γ t (h : Segment (fun w => V (a,w)) (sliceAt H a) γ 0 t)
      (h₀ : γ 0 = x) (h₁ : γ t = y) : Bounded (fun w => V (a,w)) (sliceAt H a) γ t k :=
    hk a _ γ t hc hd (h₀.symm ▸ hx) (h₁.symm ▸ hy) h
  exact (marked_iff hdepth).mp hm

theorem global_marks (ht : Tests L) (hm : Recovery.MonotoneFamily L V)
    (ha : ∀ a, Regular (fun z => V (a,z))) (hv : DefMap L univ V)
    (hw : Definable L W) (hh : Definable L H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable L (markedReturns V W H) := by
  obtain ⟨k,hk⟩ := first_depth ht hv ha hw
  exact Recovery.global_marks_of_depth hm hw hh k fun a γ t h hx hy =>
    hk a _ γ t (hc a) (hd a) hx hy h

theorem global_returns (ht : Tests L) (hm : Recovery.MonotoneFamily L V)
    (ha : ∀ a, Regular (fun z => V (a,z))) (hv : DefMap L univ V)
    (hw : Definable L W) (hh : Definable L H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable L (returns V W H) := returns_definable_of_marks (global_marks ht hm ha hv hw hh hc hd)

end Speissegger.COne
