module

public import Speissegger.Cycles.Transverse
public import DulacOmin.Selection
public import DulacOmin.Source

@[expose] public section

/-! # A uniform finite list of full connected components -/

noncomputable section
open Set Dulac Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Cycles

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {D : Set (A × Plane)} (K : Pieces sourceAtoms D)

def saturated (i : K.Index) : Set (A × Plane) :=
  {w | ∃ x ∈ sliceAt (K.piece i) w.1, w.2 ∈ connectedComponentIn (sliceAt D w.1) x}

theorem saturation_definable (hD : Definable sourceAtoms D) (i : K.Index) :
    Definable sourceAtoms (saturated K i) := by
  let z := DefMap.var (T := sourceAtoms) (X := (A × Plane) × Plane)
  exact (((z.fst.fst.pair z.snd).test (K.definable i)).inter
    ((z.fst.fst.pair (z.snd.pair z.fst.snd)).test (K.relation hD))).ex

theorem saturated_fiber (i : K.Index) (a : A) : sliceAt (saturated K i) a = ∅ ∨
    ∃ x ∈ sliceAt D a, sliceAt (saturated K i) a = connectedComponentIn (sliceAt D a) x := by
  have hs : sliceAt (K.piece i) a ⊆ sliceAt D a := fun y hy => (K.cover (a,y)).mpr ⟨i,hy⟩
  by_cases he : (sliceAt (K.piece i) a).Nonempty
  · obtain ⟨x,hx⟩ := he
    have hsub := (K.conn i a).subset_connectedComponentIn hx hs
    right
    refine ⟨x,hs hx,Set.ext fun y => ⟨?_,fun hy => ⟨x,hx,hy⟩⟩⟩
    rintro ⟨z,hz,hy⟩
    rw [connectedComponentIn_eq (hsub hz)]
    exact hy
  left
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨z,hz,_⟩ => he ⟨z,hz⟩

theorem saturation_cover (a : A) (x : Plane) : x ∈ sliceAt D a ↔ ∃ i, x ∈ sliceAt (saturated K i) a := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := (K.cover _).mp hx
    exact ⟨i,x,hi,mem_connectedComponentIn hx⟩
  rintro ⟨i,z,_,h⟩
  exact connectedComponentIn_subset _ _ h

end Speissegger.Cycles
