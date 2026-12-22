module

public import Speissegger.Correspondence.GraphEdges
public import Speissegger.Correspondence.Progression

/-!
# Progression in compact intrinsic analytic families

For each index the slices are either empty or planar cells,
or graphs in spherical charts. Splitting a cell index according
to a definable partition of the parameter space is allowed,
using empty cells outside each piece.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere

variable {X Y : Space → Space} {H J : Set Space} {x y z : Space}


variable {ι A : Type}

def familyForward (V : A × Space → Space) (W : Set (A × Space)) (C : ι → Set (A × Space))
    (p : A × Space) : Space :=
  forward (fun z => V (p.1,z)) (sliceAt W p.1) (range (fun i => sliceAt (C i) p.1)) p.2

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {B : Set A} {V : A × Space → Space} {W : Set (A × Space)} {C : ι → Set (A × Space)}

structure FamilySections (B : Set A) (W : Set (A × Space)) (C : ι → Set (A × Space)) : Prop where
  gates : Definable sourceAtoms W
  sphere : W ⊆ B ×ˢ globe
  cells : ∀ i, Definable sourceAtoms (C i)
  surface : ∀ i, C i ⊆ B ×ˢ globe
  shape : ∀ i, (∀ a ∈ B, sliceAt (C i) a = ∅ ∨ Nonempty (Plane ≃ₜ sliceAt (C i) a)) ∨
    (∀ a ∈ B, GraphCell (sliceAt (C i) a))
  disjoint : ∀ i, Disjoint W (C i)

theorem FamilySections.edge (h : FamilySections B W C)
    (hB : IsCompact B) (hb : Definable sourceAtoms B) (ha : Intrinsic B V)
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z))) (i : ι) :
    Definable sourceAtoms (cellEdges V B (C i)) := by
  rcases h.shape i with he | hg
  · exact intrinsic_cells hB hb ha ht (h.cells i) (h.surface i) he
  exact graph_edges hB hb ha ht (h.cells i) hg

def familySuccessors (V : A × Space → Space) (W : Set (A × Space)) (C : ι → Set (A × Space)) :
    Set ((A × Space) × Space) :=
  {z | (z.1.2,z.2) ∈ successors (fun p => V (z.1.1,p)) (sliceAt W z.1.1)
    (range (fun i => sliceAt (C i) z.1.1))}

theorem FamilySections.steps [Finite ι] (h : FamilySections B W C)
    (hB : IsCompact B) (hb : Definable sourceAtoms B) (ha : Intrinsic B V)
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z))) :
    Definable sourceAtoms (familySuccessors V W C) := by
  let G := ⋃ i, cellEdges V B (C i)
  have hG : Definable sourceAtoms G := .finite_iUnion (h.edge hB hb ha ht)
  let F := fun z : (A × Space) × Space => (z.1.1,z.1.2,z.2)
  have he : familySuccessors V W C = {z | z.1 ∈ W} ∩ ({z | (z.1.1,z.2) ∈ W} ∩
      ({z | z.1.2 - z.2 = 0}ᶜ ∩ F ⁻¹' G)) := by
    ext ⟨⟨a,x⟩,y⟩
    constructor
    · rintro ⟨hx,hy,hne,_,⟨i,rfl⟩,hp⟩
      have hd := Set.disjoint_left.mp (h.disjoint i)
      exact ⟨hx,hy,sub_ne_zero.mpr hne,mem_iUnion_of_mem i ⟨(h.sphere hx).1,hd hx,hd hy,hp⟩⟩
    rintro ⟨hx,hy,hn,hh⟩
    obtain ⟨i,_,_,_,hp⟩ := mem_iUnion.mp hh
    exact ⟨hx,hy,sub_ne_zero.mp hn,sliceAt (C i) a,⟨i,rfl⟩,hp⟩
  rw [he]
  let p := DefMap.var (T := sourceAtoms) (X := (A × Space) × Space)
  exact (p.fst.test h.gates).inter (((p.fst.fst.pair p.snd).test h.gates).inter
    (((p.fst.snd.sub p.snd).test .origin).compl.inter
      ((p.fst.fst.pair (p.fst.snd.pair p.snd)).test hG)))

lemma FamilySections.unique (h : FamilySections B W C) (ha : Intrinsic B V)
    {a : A} (hy : ((a,x),y) ∈ familySuccessors V W C)
    (hz : ((a,x),z) ∈ familySuccessors V W C) : y = z := by
  obtain ⟨hx,hy,_,_,⟨i,rfl⟩,hp⟩ := hy
  obtain ⟨_,hz,_,_,⟨j,rfl⟩,hq⟩ := hz
  have he : EqOn (fun z => V (a,z)) (fun z => extend V (a,z)) globe :=
    fun _ h => (extend_eq V a h).symm
  exact (hp.congr he).unique (hq.congr he) (ha.ambient_slice (h.sphere hx).1)
    (Set.disjoint_left.mp (h.disjoint j) hy) (Set.disjoint_left.mp (h.disjoint i) hz)

lemma FamilySections.eval (h : FamilySections B W C) (ha : Intrinsic B V)
    {a : A} (hy : ((a,x),y) ∈ familySuccessors V W C) : familyForward V W C (a,x) = y := by
  have he : ∃ y, (x,y) ∈ successors (fun p => V (a,p)) (sliceAt W a)
    (range (fun i => sliceAt (C i) a)) := ⟨y,hy⟩
  rw [familyForward,forward,dite_eq_left he]
  exact h.unique ha he.choose_spec hy

theorem FamilySections.progression [Finite ι] (h : FamilySections B W C)
    (hB : IsCompact B) (hb : Definable sourceAtoms B) (ha : Intrinsic B V)
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z))) :
    DefMap sourceAtoms univ (familyForward V W C) := by
  let E := familySuccessors V W C
  let D := {p | ∃ y, (p,y) ∈ E}
  have hE := h.steps hB hb ha ht
  have hd : Definable sourceAtoms D := hE.ex
  have hzero (a : A) (x : Space) (hn : (a,x) ∉ D) : familyForward V W C (a,x) = 0 :=
    forward_default hn
  have he : graphOn univ (familyForward V W C) = E ∪ graphOn Dᶜ (fun _ => (0:Space)) := by
    ext ⟨⟨a,x⟩,y⟩
    constructor
    · rintro ⟨_,hy⟩
      change familyForward V W C (a,x) = y at hy
      subst y
      by_cases hx : (a,x) ∈ D
      · left
        obtain ⟨y,hy⟩ := hx
        rw [h.eval ha hy]
        exact hy
      exact .inr ⟨hx,(hzero _ _ hx).symm⟩
    rintro (hy | ⟨hx,hy⟩)
    · exact ⟨mem_univ _,h.eval ha hy⟩
    exact ⟨mem_univ _,(hzero _ _ hx).trans hy⟩
  rw [DefMap,he]
  exact hE.union ((DefMap.const (0:Space)).restrict hd.compl (subset_univ _)).graph

end Speissegger.Sphere
