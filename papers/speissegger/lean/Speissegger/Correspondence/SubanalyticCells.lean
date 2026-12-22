module

public import Speissegger.Correspondence.JointCells
public import Speissegger.COne.Conclusions

/-!
# Forward progression for globally subanalytic spherical families

The field is continuously differentiable only in the phase variables
and only within its fibre domain. The allowed cells are cut down to
this domain after the spherical complement is formed.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere


variable {ι A : Type} [Finite ι] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {D W : Set (A × Space)} {V : A × Space → Space} {C : ι → Set (A × Space)}

theorem subanalytic_progression_on (hv : Subanalytic.Global (graphOn D V))
    (hr : COne.Spherical.RegularDomain D V)
    (hw : Definable sourceAtoms W) (hc : ∀ i, Definable sourceAtoms (C i))
    (hd : ∀ i, Disjoint W (C i)) (hn : ∀ i a, IsPreconnected (globe \ sliceAt (C i) a)) :
    DefMap sourceAtoms univ (familyForward V (W ∩ D) (fun i => C i ∩ D)) := by
  have hs (a) : SmoothWithin (sliceAt D a) (fun z => V (a,z)) :=
    SmoothWithin.of_charts fun n hn _ hz =>
      (hr.regularChart a n hn).contDiffAt ((hr.openChart a n hn).mem_nhds hz)
  refine progression_of_returns hs hw hd fun i => ?_
  refine COne.Spherical.first_returns hv hr (outside_definable (hc i)) (hc i)
    (fun _ h => h.1.2) ?_ ?_
  · intro a
    rw [outside_slice]
    exact hn i a
  exact fun a => disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁

theorem subanalytic_progression (hv : Subanalytic.Global (graphOn D V))
    (hr : COne.Spherical.RegularDomain D V)
    (hw : Definable sourceAtoms W) (hc : ∀ i, Definable sourceAtoms (C i))
    (hsw : W ⊆ D) (hsc : ∀ i, C i ⊆ D) (hgc : ∀ i, C i ⊆ univ ×ˢ globe)
    (hd : ∀ i, Disjoint W (C i))
    (he : ∀ i a, sliceAt (C i) a = ∅ ∨
      Nonempty (ℝ ≃ₜ sliceAt (C i) a) ∨ Nonempty (Plane ≃ₜ sliceAt (C i) a)) :
    DefMap sourceAtoms univ (familyForward V W C) := by
  have hn (i) (a) : IsPreconnected (globe \ sliceAt (C i) a) :=
    cell_complement (fun _ h => (hgc i h).2) (he i a)
  have h := subanalytic_progression_on hv hr hw hc hd hn
  have hC : (fun i => C i ∩ D) = C := funext fun i => inter_eq_left.mpr (hsc i)
  rwa [inter_eq_left.mpr hsw,hC] at h

end Speissegger.Sphere
