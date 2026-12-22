module

public import Speissegger.Correspondence.Family
public import Speissegger.Correspondence.Smooth

/-!
# Restricting a return to the two gates

Use the whole complement of an allowed cell as the connected
section. Only points in the given field domain may participate in
the trajectory. No connectivity of the intersection of the section
and the domain is assumed here.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere


variable {ι A : Type}

/-- The spherical complement in each parameter fibre. -/
def outside (H : Set (A × Space)) := (univ ×ˢ globe) \ H

lemma outside_slice (H : Set (A × Space)) (a : A) :
    sliceAt (outside H) a = globe \ sliceAt H a := by
  ext z
  change ((a ∈ univ ∧ z ∈ globe) ∧ (a,z) ∉ H) ↔ (z ∈ globe ∧ (a,z) ∉ H)
  simp

variable {V : A × Space → Space} {D W : Set (A × Space)} {C : ι → Set (A × Space)}

lemma joint_unique (hr : ∀ a, SmoothWithin (sliceAt D a) (fun z => V (a,z)))
    (hd : ∀ i, Disjoint W (C i)) {p : A × Space} {y z : Space}
    (hy : (p,y) ∈ familySuccessors V (W ∩ D) (fun i => C i ∩ D))
    (hz : (p,z) ∈ familySuccessors V (W ∩ D) (fun i => C i ∩ D)) : y = z := by
  obtain ⟨hx,hy,_,_,⟨i,rfl⟩,h⟩ := hy
  obtain ⟨_,hz,_,_,⟨j,rfl⟩,g⟩ := hz
  exact h.smooth_unique g (hr p.1) (fun _ h => h.2) (fun _ h => h.2) hx.2 hy.2 hz.2
    (fun h => disjoint_left.mp (hd j) hy.1 h.1) (fun h => disjoint_left.mp (hd i) hz.1 h.1)

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

lemma outside_definable {H : Set (A × Space)} (h : Definable sourceAtoms H) :
    Definable sourceAtoms (outside H) := (surface_definable .full).inter h.compl

theorem steps_of_returns [Finite ι] (hr : ∀ a, SmoothWithin (sliceAt D a) (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hd : ∀ i, Disjoint W (C i))
    (hf : ∀ i, Definable sourceAtoms (returns V (outside (C i) ∩ D) (C i ∩ D))) :
    Definable sourceAtoms (familySuccessors V (W ∩ D) (fun i => C i ∩ D)) := by
  let G := ⋃ i, returns V (outside (C i) ∩ D) (C i ∩ D)
  have hG : Definable sourceAtoms G := .finite_iUnion hf
  let F := fun z : (A × Space) × Space => (z.1.1,z.1.2,z.2)
  have he : familySuccessors V (W ∩ D) (fun i => C i ∩ D) =
      {z | z.1 ∈ W} ∩ ({z | (z.1.1,z.2) ∈ W} ∩ ({z | z.1.2 - z.2 = 0}ᶜ ∩ F ⁻¹' G)) := by
    ext ⟨⟨a,x⟩,y⟩
    constructor
    · rintro ⟨hx,hy,hne,_,⟨i,rfl⟩,hp⟩
      refine ⟨hx.1,hy.1,sub_ne_zero.mpr hne,mem_iUnion_of_mem i ?_⟩
      refine ⟨?_,?_,hp.smooth_travel (hr a) hx.2 hy.2⟩
      · exact ⟨⟨⟨mem_univ _,hp.1⟩,disjoint_left.mp (hd i) hx.1⟩,hx.2⟩
      exact ⟨⟨⟨mem_univ _,hp.2.1⟩,disjoint_left.mp (hd i) hy.1⟩,hy.2⟩
    rintro ⟨hx,hy,hn,h⟩
    obtain ⟨i,h₀,h₁,h⟩ := mem_iUnion.mp h
    exact ⟨⟨hx,h₀.2⟩,⟨hy,h₁.2⟩,sub_ne_zero.mp hn,_,⟨i,rfl⟩,h.passage⟩
  rw [he]
  let p := DefMap.var (T := sourceAtoms) (X := (A × Space) × Space)
  exact (p.fst.test hw).inter (((p.fst.fst.pair p.snd).test hw).inter
    (((p.fst.snd.sub p.snd).test .origin).compl.inter
      ((p.fst.fst.pair (p.fst.snd.pair p.snd)).test hG)))

theorem progression_of_steps (hE : Definable sourceAtoms (familySuccessors V W C))
    (huniq : ∀ {p y z}, (p,y) ∈ familySuccessors V W C → (p,z) ∈ familySuccessors V W C → y = z) :
    DefMap sourceAtoms univ (familyForward V W C) := by
  let E := familySuccessors V W C
  let B := {p | ∃ y, (p,y) ∈ E}
  have hb : Definable sourceAtoms B := hE.ex
  have hval {p : A × Space} {y : Space} (hy : (p,y) ∈ E) : familyForward V W C p = y := by
    have he : ∃ y, (p.2,y) ∈ successors (fun z => V (p.1,z)) (sliceAt W p.1)
      (range (fun i => sliceAt (C i) p.1)) := ⟨y,hy⟩
    rw [familyForward,forward,dite_eq_left he]
    exact huniq he.choose_spec hy
  have hzero (p) (hn : p ∉ B) : familyForward V W C p = 0 := forward_default hn
  have he : graphOn univ (familyForward V W C) = E ∪ graphOn Bᶜ (fun _ => (0:Space)) := by
    ext ⟨p,y⟩
    constructor
    · rintro ⟨_,hy⟩
      change familyForward V W C p = y at hy
      subst y
      by_cases hx : p ∈ B
      · left
        obtain ⟨y,hy⟩ := hx
        rwa [hval hy]
      exact .inr ⟨hx,(hzero _ hx).symm⟩
    rintro (hy | ⟨hx,hy⟩)
    · exact ⟨mem_univ _,hval hy⟩
    exact ⟨mem_univ _,(hzero _ hx).trans hy⟩
  rw [DefMap,he]
  exact hE.union ((DefMap.const (0:Space)).restrict hb.compl (subset_univ _)).graph

theorem progression_of_returns [Finite ι] (hr : ∀ a, SmoothWithin (sliceAt D a) (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hd : ∀ i, Disjoint W (C i))
    (hf : ∀ i, Definable sourceAtoms (returns V (outside (C i) ∩ D) (C i ∩ D))) :
    DefMap sourceAtoms univ (familyForward V (W ∩ D) (fun i => C i ∩ D)) :=
  progression_of_steps (steps_of_returns hr hw hd hf) (joint_unique hr hd)

end Speissegger.Sphere
