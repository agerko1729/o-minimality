module

public import Speissegger.Recovery.Vertical

@[expose] public section

/-!
# Uniform depth of planar analytic first returns

The counting proof is adapted from DulacOmin.ReturnBounds. The
dyadic multiplicity test supplies a bound on the required vertical
derivatives for every definable family with analytic phase fibres.
No compactness and no parameter regularity are required here.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Connector Hilbert16.Interior.Bridge DulacOmin
open DulacOmin.Returns

namespace Speissegger.Recovery

set_option autoImplicit false

private theorem bounded_union {ι Y : Type} [Fintype ι] (F : ι → Set Y) (N : ι → ℕ)
    (h : ∀ i, (F i).encard ≤ N i) : (⋃ i, F i).encard ≤ (∑ i, N i : ℕ) := by
  classical
  have ho (s : Finset ι) : (⋃ i ∈ s, F i).encard ≤ (∑ i ∈ s, N i : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.set_biUnion_insert, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (h i) ih)
  simpa using ho Finset.univ


variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {T : Set Atom} {W : Set (A × Plane)}

def level (V : A × Plane → Plane) (W : Set (A × Plane)) (i : ℕ) : Set (A × Plane) :=
  {w | w ∉ W ∧ (V w).1 = 0 ∧ (V w).2 ≠ 0 ∧ jet V i w = 0 ∧ jet V (i+1) w ≠ 0}

theorem level_definable (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ)
    (hv : DefMap T univ V) (hw : Definable T W) (i : ℕ) : Definable T (level V W i) := by
  have h (n) := (jet_definable ha hv n).test Definable.origin
  exact hw.compl.inter ((hv.fst.test Definable.origin).inter
    ((hv.snd.test Definable.origin).compl.inter ((h i).inter (h (i+1)).compl)))

theorem depth_of_crossings (hbound : PlanarBound T)
    (hX : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) (hv : DefMap T univ V)
    {W : Set (A × Plane)} (hw : Definable T W) :
    ∃ n, ∀ (a : A) (H : Set Plane), Disjoint H (sliceAt W a) → ∀ (γ : ℝ → Plane) (t : ℝ),
      Segment (fun z => V (a,z)) H γ 0 t → InjOn γ (Ioo 0 t) →
      (∀ S, Geometry.TransversePiece (fun z => V (a,z)) S → Disjoint S (sliceAt W a) →
        (∀ x ∈ S, (V (a,x)).1 = 0) → (γ '' Ioo 0 t ∩ S).Subsingleton) →
        Bounded (fun z => V (a,z)) H γ t n := by
  classical
  obtain ⟨d,hd⟩ := vertical_dichotomy hbound hX hv
  choose N hN using (fun i : Fin d => hbound (level_definable hX hv hw i.val))
  let n := ∑ i, N i
  refine ⟨2*(n+2), fun a H hH γ t h hi hsingle => ?_⟩
  let X := fun z => V (a,z)
  have ha (x) : AnalyticAt ℝ X x := hX a x (mem_univ _)
  by_cases hline : ∃ s ∈ Icc 0 t, ∀ y, (X ((γ s).1,y)).1 = 0
  · obtain ⟨s, hs, hl⟩ := hline
    have hzero := h.line ha hs hl
    intro u v hu huv hv'
    apply Leg.chain
    apply (h.restrict hu huv hv').leg false
    intro w hw' hz
    have htime := Icc_subset_Icc hu hv' hw'
    exact h.regular _ htime (Prod.ext (hzero _ htime) hz)
  let F := fun i : Fin d => sliceAt (level V W i.val) a
  let K := fun i => {u ∈ Ioo 0 t | γ u ∈ F i}
  have hF (i : Fin d) (x) (hx : x ∈ F i) :
      Geometry.TransversePiece X (connectedComponentIn (F i) x) := by
    apply transverse_level (analytic_jet hX i.val a) isPreconnected_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx⟩
    intro z hz
    obtain ⟨_, h₁, h₂, h₃, h₄⟩ := connectedComponentIn_subset _ _ hz
    exact ⟨h₃, h₄, h₁, h₂⟩
  have hK (i) : (K i).encard ≤ N i :=
    (count_intersections hi (S := F i) (fun x hx => hsingle _ (hF i x hx)
      (Set.disjoint_left.mpr fun _ hz => (connectedComponentIn_subset _ _ hz).1)
      (fun _ hz => (connectedComponentIn_subset _ _ hz).2.1))).trans
      (hN i a)
  have hsub : {u ∈ Ioo 0 t | (X (γ u)).1 = 0} ⊆ ⋃ i, K i := by
    rintro u ⟨hu,hx⟩
    have hy : (X (γ u)).2 ≠ 0 := fun he => h.regular _ (Ioo_subset_Icc_self hu) (Prod.ext hx he)
    rcases hd a (γ u) hx with hl | ⟨i,hi⟩
    · exact (hline ⟨u,Ioo_subset_Icc_self hu,hl⟩).elim
    exact mem_iUnion_of_mem i ⟨hu,Set.disjoint_left.mp hH (h.inside _ hu),hx,hy,hi⟩
  exact h.bounded_of_cuts (continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt)
    ((encard_mono hsub).trans (bounded_union K N hK))

theorem family_depth (hbound : PlanarBound T)
    (hX : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) (hv : DefMap T univ V)
    {W : Set (A × Plane)} (hw : Definable T W) (hconn : ∀ a, IsPreconnected (sliceAt W a)) :
    ∃ n, ∀ (a : A) (H : Set Plane), Disjoint H (sliceAt W a) → ∀ (γ : ℝ → Plane) (t : ℝ),
      Segment (fun z => V (a,z)) H γ 0 t → γ 0 ∈ sliceAt W a → γ t ∈ sliceAt W a →
        Bounded (fun z => V (a,z)) H γ t n := by
  obtain ⟨n,hn⟩ := depth_of_crossings hbound hX hv hw
  refine ⟨n,fun a H hH γ t h h₀ h₁ => ?_⟩
  have ha (x) := hX a x (mem_univ _)
  exact hn a H hH γ t h (h.inj_open ha h₀ hH)
    fun _ ht hs _ => h.single ha (hconn a) h₀ h₁ hH ht hs

theorem depth_in_domain (hbound : PlanarBound T)
    (hX : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) (hv : DefMap T univ V)
    {G : Set (A × Plane)} (hg : Definable T G)
    (hf : ∀ a, FewCrossings (fun z => V (a,z)) (sliceAt G a)) :
    ∃ n, ∀ a (H : Set Plane), H ⊆ sliceAt G a → ∀ γ t,
      Segment (fun z => V (a,z)) H γ 0 t → γ 0 ∈ sliceAt G a → γ t ∈ sliceAt G a →
      Bounded (fun z => V (a,z)) H γ t n := by
  classical
  obtain ⟨n,hn⟩ := depth_of_crossings hbound hX hv hg.compl
  refine ⟨n,fun a H hH γ t h h₀ h₁ => ?_⟩
  obtain ⟨hi,hs⟩ := hf a γ t ⟨h.lt,h.deriv,h.regular,fun _ hz => hH (h.inside _ hz)⟩ h₀ h₁
  apply hn a H (Set.disjoint_left.mpr fun _ hz hn => hn (hH hz)) γ t h hi
  exact fun _ ht hd => hs _ ht (fun _ hz => not_not.mp (Set.disjoint_left.mp hd hz))

end Speissegger.Recovery

