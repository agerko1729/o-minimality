module

public import Speissegger.Subanalytic.Witness.Intervals

/-!
# A lifted filter in which the witness is free to vary

The fine filter tests the given witness. The coarse filter records
only strict comparisons with old functions. Its large sets therefore
contain nonempty open intervals over a large set of base points.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Witness


open Classical in
def coarse (K : Algebra p) (v : X → ℝ) : Filter (X × ℝ) where
  sets := {U | ∃ (S : Finset (Below K v)) (T : Finset (Above K v)),
    ∀ᶠ x in p.l, ∀ y ∈ window S T x, (x,y) ∈ U}
  univ_sets := ⟨∅,∅,.of_forall fun _ _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨S,T,h⟩ hsub
    exact ⟨S,T,h.mono (fun _ hx y hy => hsub (hx y hy))⟩
  inter_sets := by
    rintro _ _ ⟨S,T,h⟩ ⟨S',T',h'⟩
    refine ⟨S ∪ S',T ∪ T',?_⟩
    filter_upwards [h,h'] with x hx hx' y hy
    exact ⟨hx y (window_antitone S T Finset.subset_union_left Finset.subset_union_left x hy),
      hx' y (window_antitone S' T' Finset.subset_union_right Finset.subset_union_right x hy)⟩

def place (K : Algebra p) (v : X → ℝ) : Place (X × ℝ) where
  u := p.u.map fun x => (x,v x)
  l := coarse K v
  le := by
    rintro U ⟨S,T,h⟩
    change ∀ᶠ x in p.u, (x,v x) ∈ U
    filter_upwards [h.filter_mono p.le,window_actual S T] with x hx hy
    exact hx _ hy

theorem proj (K : Algebra p) (v : X → ℝ) :
    Tendsto Prod.fst (place K v).l p.l :=
  fun _ h => ⟨∅,∅,eventually_of_mem h fun _ hx _ _ => hx⟩

theorem actual {P : X × ℝ → Prop} :
    (∀ᶠ z in (place K v).u, P z) ↔ ∀ᶠ x in p.u, P (x,v x) := Iff.rfl

theorem open_fibre {P : X × ℝ → Prop} (h : ∀ᶠ z in (place K v).l, P z) :
    ∀ᶠ x in p.l, ∃ I : Set ℝ, I.Nonempty ∧ IsOpen I ∧ ∀ y ∈ I, P (x,y) := by
  obtain ⟨S,T,he⟩ := h
  filter_upwards [window_nonempty S T,he] with x hx hy
  exact ⟨_,hx,window_open S T x,hy⟩

theorem descends {P : X × ℝ → Prop} (h : ∀ᶠ z in (place K v).l, P z) :
    ∀ᶠ x in p.l, ∃ y, P (x,y) := by
  filter_upwards [open_fibre h] with x hx
  obtain ⟨_,⟨y,hy⟩,_,he⟩ := hx
  exact ⟨y,he y hy⟩

theorem project (K : Algebra p) (v : X → ℝ) : Filter.map Prod.fst (place K v).l = p.l := by
  apply le_antisymm (proj K v)
  intro U h
  have hs : ∀ᶠ z in (place K v).l, z.1 ∈ U := h
  exact (descends hs).mono fun _ h => h.choose_spec

theorem below (hb : K.mem f) (he : ∀ᶠ x in p.u, f x < v x) :
    ∀ᶠ z in (place K v).l, f z.1 < z.2 := by
  let b : Below K v := ⟨f,hb,he⟩
  exact ⟨{b},∅,.of_forall fun _ _ h => h.1 b (Finset.mem_singleton_self b)⟩

theorem above (hb : K.mem f) (he : ∀ᶠ x in p.u, v x < f x) :
    ∀ᶠ z in (place K v).l, z.2 < f z.1 := by
  let b : Above K v := ⟨f,hb,he⟩
  exact ⟨∅,{b},.of_forall fun _ _ h => h.2 b (Finset.mem_singleton_self b)⟩

end Witness
end Speissegger.Subanalytic
