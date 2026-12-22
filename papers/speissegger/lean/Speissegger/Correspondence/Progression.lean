module

public import Speissegger.Correspondence.IntrinsicCells

/-!
# The forward progression through one adjacent cell

The gates contain both ends of each passage. They may be disconnected.
A step goes from a gate to a distinct gate point through one of the
specified cell interiors. The origin in ambient space serves as the
extra default symbol, and lies off the sphere.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere

variable {X Y : Space → Space} {H J : Set Space} {x y z : Space}


structure Sections (W : Set Space) (C : Set (Set Space)) : Prop where
  gates : Definable sourceAtoms W
  sphere : W ⊆ globe
  finite : C.Finite
  cells : ∀ H ∈ C, Cell H
  avoids : ∀ H ∈ C, Disjoint W H

def successors (X : Space → Space) (W : Set Space) (C : Set (Set Space)) : Set Pair :=
  {p | p.1 ∈ W ∧ p.2 ∈ W ∧ p.1 ≠ p.2 ∧ ∃ H ∈ C, Passage X H p.1 p.2}

open Classical in
def forward (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (x : Space) : Space :=
  if h : ∃ y, (x,y) ∈ successors X W C then h.choose else 0

variable {W : Set Space} {C : Set (Set Space)}

theorem Sections.successors (h : Sections W C) (ha : AnalyticField X) :
    Definable sourceAtoms (Sphere.successors X W C) := by
  have : Finite C := h.finite.to_subtype
  let G := ⋃ H : C, cellEdge X H.val
  have hG : Definable sourceAtoms G := .finite_iUnion fun H => ha.cell (h.cells _ H.property)
  have he : Sphere.successors X W C = {p : Pair | p.1 ∈ W} ∩
      ({p : Pair | p.2 ∈ W} ∩ ({p : Pair | p.1 - p.2 = 0}ᶜ ∩ G)) := by
    ext p
    constructor
    · rintro ⟨hx,hy,hn,H,hH,hp⟩
      have hd := Set.disjoint_left.mp (h.avoids H hH)
      exact ⟨hx,hy,sub_ne_zero.mpr hn,mem_iUnion_of_mem ⟨H,hH⟩ ⟨hd hx,hd hy,hp⟩⟩
    rintro ⟨hx,hy,hn,hh⟩
    obtain ⟨H,_,_,hp⟩ := mem_iUnion.mp hh
    exact ⟨hx,hy,sub_ne_zero.mp hn,H.val,H.property,hp⟩
  rw [he]
  let p := DefMap.var (T := sourceAtoms) (X := Pair)
  exact (p.fst.test h.gates).inter ((p.snd.test h.gates).inter
    (((p.fst.sub p.snd).test .origin).compl.inter hG))

theorem Sections.unique (h : Sections W C) (ha : AnalyticField X)
    (hy : (x,y) ∈ Sphere.successors X W C) (hz : (x,z) ∈ Sphere.successors X W C) : y = z := by
  obtain ⟨Y,he,hY⟩ := ha.extension
  obtain ⟨_,hy,_,H,hH,hy'⟩ := hy
  obtain ⟨_,hz,_,J,hJ,hz'⟩ := hz
  exact (hy'.congr he).unique (hz'.congr he) hY
    (Set.disjoint_left.mp (h.avoids J hJ) hy) (Set.disjoint_left.mp (h.avoids H hH) hz)

theorem Sections.forward_eq (h : Sections W C) (ha : AnalyticField X)
    (hy : (x,y) ∈ Sphere.successors X W C) : forward X W C x = y := by
  have he : ∃ z, (x,z) ∈ Sphere.successors X W C := ⟨y,hy⟩
  rw [forward,dite_eq_left he]
  exact h.unique ha he.choose_spec hy

theorem forward_default (hx : ¬ ∃ y, (x,y) ∈ successors X W C) :
    forward X W C x = 0 := dite_eq_right hx

theorem Sections.progression (h : Sections W C) (ha : AnalyticField X) :
    DefMap sourceAtoms univ (forward X W C) := by
  let E := Sphere.successors X W C
  let D := {x | ∃ y, (x,y) ∈ E}
  have hd : Definable sourceAtoms D := (h.successors ha).ex
  have he : graphOn univ (forward X W C) = E ∪ graphOn Dᶜ (fun _ => (0:Space)) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨_,hy⟩
      change forward X W C x = y at hy
      subst y
      by_cases hx : x ∈ D
      · left
        obtain ⟨y,hy⟩ := hx
        rw [h.forward_eq ha hy]
        exact hy
      right
      exact ⟨hx,(forward_default (X := X) (W := W) (C := C) (x := x) hx).symm⟩
    rintro (hy | ⟨hx,hy⟩)
    · exact ⟨mem_univ _,h.forward_eq ha hy⟩
    exact ⟨mem_univ _,(forward_default (X := X) (W := W) (C := C) (x := x) hx).trans hy⟩
  rw [DefMap,he]
  exact (h.successors ha).union ((DefMap.const (0:Space)).restrict hd.compl (subset_univ _)).graph

end Speissegger.Sphere
