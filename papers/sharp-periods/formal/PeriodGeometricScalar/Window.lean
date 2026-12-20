module

public import PeriodGeometricScalar.Domain

@[expose] public section

/-!
# Real coordinates of an affine component and their continuous inverse
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

open Boxes
variable {S : Schemes.Space} {j : ℕ}

def decode (z : RealSpace (j+j)) := Grid.join (Fin.append (0 : RealSpace 0) z)

@[simp] theorem split_decode (z : RealSpace (j+j)) : Grid.split (decode z) = z := by
  rw [decode,Etale.split_join,suffix_append]

@[simp] theorem decode_split (z : Space j) : decode (Grid.split z) = z := Grid.join_split _ _

theorem decode_tail {k : ℕ} (z : RealSpace (k+(j+j))) : decode (suffix z) = Grid.join z := by
  rw [← Etale.split_join,decode_split]

theorem copy_pad : Copy (fun z : RealSpace j => Fin.append (0 : RealSpace 0) z) :=
  (show Copy (fun _ : RealSpace j => (0 : RealSpace 0)) from
    ⟨Fin.elim0,fun _ i => Fin.elim0 i⟩).append (Copy.refl j)

theorem decode_cont : Continuous (decode (j := j)) := by
  obtain ⟨σ,h⟩ := copy_pad (j := j+j)
  exact Grid.join_continuous.comp (continuous_pi fun i => by
    simp only [h]
    exact continuous_apply _)

variable {M : S.left.Modules} (C : Chart M) (s : C.Pieces)

abbrev dim := C.n+C.Q.a

def coordinates : Set (RealSpace (dim C+dim C)) := {z | decode z ∈ (C.part s).part}

theorem described : Described (· ∈ coordinates C s) := (C.part_signs s).pull (Tuple.copy copy_pad)

variable (Y : Set (RealSpace (dim C+dim C))) (h : Y ⊆ coordinates C s) (ht : Described (· ∈ Y))

def chart : Window S (dim C) where
  U := C.U
  coord := C.Q.gen
  Y := Y
  semi := ht
  point := ⟨fun x => C.enter s (decode x.val),
    (C.enter_cont s).comp_continuous (decode_cont.comp continuous_subtype_val)
      (fun x => C.part_sub s (h x.prop))⟩
  mem _ := C.mem s _
  atPoint x p hp := by
    change x.val = Grid.split (C.loc p) ↔ C.enter s (decode x.val) = p
    constructor
    · intro he
      rw [he,decode_split,C.enter_loc s hp]
    · rintro rfl
      rw [C.loc_enter s (C.part_sub s (h x.prop)),split_decode]

end SharpPeriods.GeometricScalar
