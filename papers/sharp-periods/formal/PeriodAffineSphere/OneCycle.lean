module

public import PeriodAffineSphere.Column
public import PeriodCech.Travel

@[expose] public section

/-!
# Tame representatives and projection of classes from a single column
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Cech Cycles Cycles.Chains Cech.Cover.Atlas Diagram.System.Description
open SharpLN.LN

namespace Column

variable {n a m : ℕ} {B : Diagram.Bundle (shape m) (RealSpace a)}
  (F : Diagram.Coordinates B) (s : RealSpace a) (i : Fin m) (z : Chain ((B.fiber s).X (single i)) n)

theorem tame (hz : z ∈ supports (Chains.tame (F.place s (single i)) n)) : F.Tame s (one (B.fiber s) i z) := by
  intro k j
  by_cases hk : k = n
  swap
  · rw [one,place_ne _ hk,Pi.zero_apply]
    exact Submodule.zero_mem _
  subst k
  rw [one,place_eq]
  by_cases he : j = single i
  · subst j; rw [Pi.single_eq_same]; exact hz
  rw [Pi.single_eq_of_ne he]
  exact Submodule.zero_mem _

variable {X : Type} [TopologicalSpace X] {C : Transport.Bundle (RealSpace a) X}
  {U : Set (RealSpace a)} {V : Family C U m} (P : V.Realization B) (hs : s ∈ U)
  {x : (Transport.singular n).obj (C.fiber s)}

theorem project (hz : ClosedNode (D := B.fiber s) n (single i) z)
    (hx : Represents _ n (mapping ((P.fiber hs).map (single i)) n z) x) :
    P.equiv n hs ((B.fiber s).project n ⟨one (B.fiber s) i z,cycle _ _ _ hz⟩) = x :=
  comparison i z (P.fiber hs) hz hx

end Column
end SharpPeriods.AlgSphere
