module

public import Speissegger.COne.Basic
public import Speissegger.Subanalytic.Compatible
public import DulacOmin.Source

@[expose] public section

/-!
# Interface with scalar preparation

A finite partition of the unit square suffices. Auxiliary
parameters in a passage need no compatibility hypothesis;
the partition can be pulled back along any assignment.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {I J P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {X : I → Plane → Plane} {L : Set Atom}

def Partition.reindex (H : Partition X P) (f : J → I) : Partition (X ∘ f) P where
  count := H.count
  set w := H.set (w.1,f w.2)
  presented := H.presented.reparam (fun w : Fin H.count × J => (w.1,f w.2))
  within i a := H.within i (f a)
  disjoint a := H.disjoint (f a)
  cover a := H.cover (f a)
  analytic a := H.analytic (f a)
  size := H.size
  value := H.value ∘ f
  chart := H.chart
  fits a := H.fits (f a)

def WrittenPartition {I : Type} (L : Set Atom) (V : I × Plane → Plane) : Prop :=
  ∃ P : FiniteSpace, ∃ H : Partition (fun a z => V (a,z)) P.X,
    ∀ i, WrittenEntry (defAtoms L) (H.chart i).entry

theorem WrittenPartition.pull {V : I × Plane → Plane} (h : WrittenPartition L V) (p : J → I) :
    WrittenPartition L (fun w : J × Plane => V (p w.1,w.2)) := by
  obtain ⟨P,H,hw⟩ := h
  exact ⟨P,H.reindex p,hw⟩

def SubanalyticCoverage : Prop :=
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (V : A × Plane → Plane), Subanalytic.Respects V → (∀ a, Regular (fun z => V (a,z))) →
      WrittenPartition sourceAtoms V

end Speissegger.COne
