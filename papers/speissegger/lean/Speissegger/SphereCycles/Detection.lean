module

public import Speissegger.SphereCycles.Fixed

@[expose] public section

/-!
# Finite simultaneous detection, including completely singular limits

The finite set of charts is independent of the parameter and the
orbit. Only the transverse curves move. No regularity of an orbit
limit or nonvanishing hypothesis on the limiting field is used.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere Sections

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {B : Set A}

def Report (K : Sections V B) (i : Fin K.count) (n : Space) :=
  let W := wall K i n
  let R := Sphere.returns V W (through K i n)
  let G := scalarMap K i n
  DulacOmin.Named.Names Analytic.realLanguage W ∧
  DulacOmin.Named.Names Analytic.realLanguage R ∧
  DulacOmin.Named.Names Analytic.realLanguage G ∧
  (∀ a ∈ B, Cycles.Section (chartField n (field V a)) (sliceAt (K.W i) (a,n))) ∧
  (∀ a u v w, (a,u,v) ∈ G → (a,u,w) ∈ G → v = w) ∧
  (∀ a u v, (a,u,v) ∈ G ↔ ∃ x y : Plane, (a,paint n x,paint n y) ∈ R ∧ x.1 = u ∧ y.1 = v) ∧
  (∀ a u, (a,u,u) ∈ G ↔ ∃ x : Plane, x.1 = u ∧ (a,paint n x) ∈ W ∧
    ∃ C, Orbit (field V a) C ∧ pole n ∉ C ∧ paint n x ∈ C) ∧
  (∀ a u, Cycles.IsolatedFixed G a u ↔ ∃ x : Plane, x.1 = u ∧ (a,paint n x) ∈ W ∧
    ∃ C, Limit (field V a) C ∧ pole n ∉ C ∧ paint n x ∈ C) ∧
  ∀ a ∈ B, ∀ C, Orbit (field V a) C → pole n ∉ C → (C ∩ sliceAt W a).Subsingleton

def Nets (V : A × Space → Space) (B : Set A) :=
  ∃ (F : Finset Space) (K : Sections V B), (↑F : Set Space) ⊆ globe ∧
    (∀ n ∈ F, ∀ i, Report K i n) ∧
    ∀ a ∈ B, ∀ C, Orbit (field V a) C → ∃ n ∈ F, pole n ∉ C ∧ ∃ i, (C ∩ sliceAt (wall K i n) a).Nonempty

theorem System.nets (h : System V B) : Nets V B := by
  obtain ⟨K,hK,_⟩ := h.scalar
  obtain ⟨F,hF,hf⟩ := h.frames
  refine ⟨F,K,hF,fun n hn i => ?_,fun a ha C hC => ?_⟩
  · have hj : n ∈ globe := hF hn
    refine ⟨DulacOmin.Named.names (wall_named K i n),DulacOmin.Named.names (graph_named K i h hj),
      DulacOmin.Named.names (scalar_named K i h n),?_,fun _ _ _ _ => K.scalar_unique i hK,
      fun _ _ _ => scalar_iff K i h hj _ _,fun _ _ => fixed K i h hj,fun _ _ => Sections.isolated K i h hj,
      fun _ ha _ => one K i ha hj⟩
    intro a ha
    rw [← System.eq ha hj]
    exact K.transverse i (a,n) ⟨ha,hj⟩
  obtain ⟨n,hn,hm⟩ := hf a ha _ hC
  exact ⟨n,hn,hm,hit K ha (hF hn) hC hm⟩

theorem System.bound (h : System V B) :
    ∃ N : ℕ, ∀ a ∈ B, {C | Limit (field V a) C}.encard ≤ N := by
  classical
  obtain ⟨k,hk⟩ := h.detection.bound
  obtain ⟨F,hF,hf⟩ := h.frames
  refine ⟨∑ _n ∈ F, k,fun a ha => ?_⟩
  let U := fun n => (fun D => paint n '' D) '' Cycles.isolatedOrbits (chartField n (field V a)) univ
  have hd (n : Space) (hn : n ∈ F) : (U n).encard ≤ k := by
    have ht := hk (a,n) ⟨ha,hF hn⟩
    rw [System.eq ha (hF hn)] at ht
    exact (encard_image_le _ _).trans ht
  have hsub : {C | Limit (field V a) C} ⊆ ⋃ n ∈ F, U n := by
    intro C hC
    obtain ⟨n,hn,hp⟩ := hf a ha _ hC.1
    refine mem_iUnion_of_mem n (mem_iUnion_of_mem hn ?_)
    exact ⟨read n '' C,⟨hC.read (h.tangent _ ha) (hF hn) hp,subset_univ _⟩,image_read (hF hn) (hC.1.visible hp)⟩
  have hb (s : Finset Space) : s ⊆ F → (⋃ n ∈ s, U n).encard ≤ (∑ _n ∈ s, k : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro hs
      rw [Finset.sum_insert hi,Finset.set_biUnion_insert,Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (hd i (hs (Finset.mem_insert_self ..)))
        (ih ((Finset.subset_insert ..).trans hs)))
  exact (encard_mono hsub).trans (hb F (fun _ hx => hx))

structure Detection (V : A × Space → Space) (B : Set A) : Prop where
  periodic : DulacOmin.Named.Names Analytic.realLanguage (pairs V B)
  isolated : DulacOmin.Named.Names Analytic.realLanguage (limits V B)
  finiteSections : Nets V B
  bound : ∃ N : ℕ, ∀ a ∈ B, {C | Limit (field V a) C}.encard ≤ N

theorem System.detect (h : System V B) : Detection V B :=
  ⟨DulacOmin.Named.names h.periodic,DulacOmin.Named.names h.isolated,h.nets,h.bound⟩

end Speissegger.SphereCycles
