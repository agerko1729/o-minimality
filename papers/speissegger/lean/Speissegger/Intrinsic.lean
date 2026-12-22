module

public import Speissegger.Intrinsic.Chart
public import Speissegger.Intrinsic.Agreement
public import Speissegger.Recovery.SphereReturns
public import Speissegger.Analytic

@[expose] public section

/-!
# Definability of first returns on the round sphere

The field need only be analytic in local coordinates of the sphere.
A single expansion serves all compact parameter spaces and all such
fields. The time variable and the solution curve are existentially
quantified in the relation which we prove definable.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {B : Set A} {V : A × Space → Space} {W H : Set (A × Space)}

theorem intrinsic_marks (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : Intrinsic B V) (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H) (hsw : W ⊆ B ×ˢ globe)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (markedReturns V W H) := by
  have he (a) : EqOn (fun z => V (a,z)) (fun z => extend V (a,z)) globe :=
    fun _ hp => (extend_eq V a hp).symm
  rw [marks_agree he]
  exact arbitrary_marks (Analytic.compact_coverage (hB.prod globe_compact)) hB hb ha.extended
    (fun a h => (ht a h).agree (he a)) hw hh hsw hconn hd

theorem intrinsic_returns (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : Intrinsic B V) (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H) (hsw : W ⊆ B ×ˢ globe)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (returns V W H) :=
  returns_of_marks (intrinsic_marks hB hb ha ht hw hh hsw hconn hd)

end Speissegger.Sphere
