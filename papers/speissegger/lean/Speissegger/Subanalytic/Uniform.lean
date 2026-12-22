module

public import Speissegger.Subanalytic.Cover
public import Speissegger.Subanalytic.Known
public import Speissegger.Subanalytic.Partition
public import Speissegger.COne.Written
public import DulacOmin.EndpointsSupply

@[expose] public section

/-!
# One finite family of scalar rules for a subanalytic planar field

There is no compactness, boundedness or regularity assumption at
this stage. Local regularity of the nonzero velocity is needed later
to reconstruct trajectories across the boundaries of the pieces.
-/

noncomputable section
open Set Filter Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Projection DulacOmin
namespace Speissegger.Subanalytic.Phase

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {V : A × Plane → Plane}

def system (V : A × Plane → Plane) (h : Respects V) : Scalar.System where
  Index := A
  V a z := V (a,z)
  patches a U := by
    obtain ⟨K,hK,hy⟩ := (cuts U).algebra (distinct U)
    exact velocity_model a hK hy h

variable [FiniteDimensional ℝ A]

theorem local_cover (h : Respects V) (U : Generic (system V h).Index)
    {M : Set Bridge.Atom} (hM : Bridge.Supply M) : COne.LocalCover (system V h) M U := by
  let S := system V h
  have hv : Known square S.V :=
    (Respects.known h (id : A → A)).restrict encoded (fun _ _ _ => mem_univ _)
  let t := fun a x => (S.V a x).1 = 0
  have he : Decision square t := hv.fst.eq (Known.const encoded 0)
  by_cases hz : Supports U t
  · exact ⟨t,he,hz,COne.LocalRule.vertical (fun _ _ hx => hx.2)⟩
  let P := Patch.whole U
  have ht : Track U (fun x => (S.V x.1 x.2).1) :=
    ⟨P,hv.fst.restrict P.decides.yes fun _ _ h => h.1⟩
  have hr : Terminal.Regular S U := ⟨ht,ht.lift_ne (Ultrafilter.eventually_not.mpr hz)⟩
  obtain ⟨t,hd,hs,hf⟩ := respects_cover (S := S) (id : A → A) h (fun _ _ => rfl) hr M hM
  exact ⟨t,hd,hs,COne.LocalRule.of_family hf⟩

theorem written (h : Respects V) : COne.WrittenPartition sourceAtoms V :=
  COne.local_partition (system V h) (fun U => local_cover h U (supply_definable source_supply))

theorem coverage : COne.SubanalyticCoverage := by
  intro A _ _ _ V h _
  exact written h

end Speissegger.Subanalytic.Phase
