module

public import Speissegger.Cycles.Isolation
public import DulacOmin.CycleBound

@[expose] public section

/-!
# Counting cycles by their intersections with transverse sections

Use countability of isolated compact whole orbits and the uniform
component bound for the intersections. The argument does not take
a bound on the number of limit cycles as an input.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {B : Set A} {O : Set Plane}

def isolatedOrbits (X : Plane → Plane) (O : Set Plane) := {C | IsLimitCycle X C ∧ C ⊆ O}

namespace Sections

variable (K : Sections V B O) (i : Fin K.count)

def selected := {w ∈ K.W i | (w.1,w.2,w.2) ∈ limits V B O}

theorem named_selected (hl : Definable sourceAtoms (limits V B O)) :
    Definable sourceAtoms (K.selected i) := by
  let p := DefMap.var (T := sourceAtoms) (X := A × Plane)
  exact (K.named i).inter ((p.fst.pair (p.snd.pair p.snd)).test hl)

def observed (a : A) (x : Plane) := {y | ((a,x,x),y) ∈ K.marks i}

theorem observed_eq (hr : ∀ a ∈ B, Represents (field V a) O)
    (hu : ∀ a ∈ B, Unique (field V a) O) {a : A} {C : Set Plane} {x : Plane}
    (hC : IsPeriodicOrbit (field V a) C) (hs : C ⊆ O) (hx : x ∈ C) (hw : (a,x) ∈ K.W i) :
    K.observed i a x = C := by
  have ha := (K.inside i hw).1
  exact Set.ext fun y => (K.fixed_mark i hr).trans
    ⟨fun h => (pair_iff_mem ha (hu a ha) hC hs hx).mp h.2,fun h => ⟨hw,ha,C,hC,hs,hx,h⟩⟩

def attended (a : A) := {C ∈ isolatedOrbits (field V a) O | (C ∩ sliceAt (K.W i) a).Nonempty}

theorem selected_bijective (hr : ∀ a ∈ B, Represents (field V a) O)
    (hu : ∀ a ∈ B, Unique (field V a) O) (a : A) :
    BijOn (K.observed i a) (sliceAt (K.selected i) a) (K.attended i a) := by
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨hw,ha,C,hC,hs,hx,_⟩
    rw [K.observed_eq i hr hu hC.1 hs hx hw]
    exact ⟨⟨hC,hs⟩,x,hx,hw⟩
  · rintro x ⟨hw,ha,C,hC,hs,hx,_⟩ y ⟨hw',_,D,hD,hs',hy,_⟩ he
    rw [K.observed_eq i hr hu hC.1 hs hx hw,K.observed_eq i hr hu hD.1 hs' hy hw'] at he
    exact K.once a ha C hC.1 hs i ⟨hx,hw⟩ ⟨he.symm ▸ hy,hw'⟩
  rintro C ⟨⟨hC,hs⟩,x,hx,hw⟩
  exact ⟨x,⟨hw,(K.inside i hw).1,C,hC,hs,hx,hx⟩,K.observed_eq i hr hu hC.1 hs hx hw⟩

theorem covers {a : A} (ha : a ∈ B) : isolatedOrbits (field V a) O = ⋃ i, K.attended i a := by
  refine Subset.antisymm ?_ (iUnion_subset fun _ _ h => h.1)
  rintro C ⟨hc,hs⟩
  obtain ⟨i,hi⟩ := K.hits a ha _ hc.1 hs
  exact mem_iUnion_of_mem i ⟨⟨hc,hs⟩,hi⟩

theorem attended_bound (hr : ∀ a ∈ B, Represents (field V a) O)
    (hu : ∀ a ∈ B, Unique (field V a) O) (hl : Definable sourceAtoms (limits V B O)) :
    ∃ N : ℕ, ∀ a, (K.attended i a).encard ≤ N := by
  obtain ⟨n,hn⟩ := family_bound source_tests (K.named_selected i hl)
  refine ⟨n,fun a => ?_⟩
  have h := K.selected_bijective i hr hu a
  let S := sliceAt (K.selected i) a
  have hC : (K.attended i a).Countable := (countable_cycles (field V a)).mono (fun _ hc => hc.1.1)
  have hS : S.Countable := h.1.countable_of_injOn h.2.1 hC
  have hi : InjOn (connectedComponentIn S) S := by
    intro x hx y hy he
    exact hS.isTotallyDisconnected _ (connectedComponentIn_subset S x)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) (he.symm ▸ mem_connectedComponentIn hy)
  rw [← h.image_eq,h.2.1.encard_image,← hi.encard_image]
  exact hn a

include K in
theorem bound (hr : ∀ a ∈ B, Represents (field V a) O)
    (hu : ∀ a ∈ B, Unique (field V a) O) (hl : Definable sourceAtoms (limits V B O)) :
    ∃ N : ℕ, ∀ a ∈ B, (isolatedOrbits (field V a) O).encard ≤ N := by
  classical
  choose N hN using fun i => K.attended_bound i hr hu hl
  refine ⟨∑ i, N i,fun a ha => ?_⟩
  rw [K.covers ha]
  have hb (s : Finset (Fin K.count)) :
      (⋃ i ∈ s, K.attended i a).encard ≤ (∑ i ∈ s, N i : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.set_biUnion_insert,Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (hN i a) ih)
  simpa using hb Finset.univ

end Sections
end Speissegger.Cycles
