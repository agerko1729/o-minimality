module

public import Speissegger.COne.Bands
public import Speissegger.COne.Cuts

@[expose] public section

/-!
# Uniform first-return depth on arbitrary phase domains

Use only the vertical rims of the horizontal zero fibres.
They have finite height, so their regular part outside the
section has a uniform cover by transverse arcs and points.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns

namespace Speissegger.COne

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Set Atom} {W : Set (A × Plane)} {V : A × Plane → Plane}

def level (V : A × Plane → Plane) (W : Set (A × Plane)) : Set (A × Plane) :=
  {w | w.2 ∈ turning (fun z => V (w.1,z)) ∧ (V w).2 ≠ 0 ∧ w ∉ W}

theorem level_definable (hv : DefMap L univ V) (hw : Definable L W) : Definable L (level V W) := by
  let p := DefMap.var (T := L) (X := A × Plane)
  let k := DefMap.var (T := L) (X := (A × Plane) × ℝ)
  have hzero : Definable L {w : (A × Plane) × ℝ | (V (w.1.1,w.1.2.1,w.2)).1 = 0} :=
    ((k.fst.fst.pair (k.fst.snd.fst.pair k.snd)).map hv).fst.test .origin
  have hnear := local_definable hzero p.snd.snd
  exact ((hv.fst.test .origin).inter hnear.compl).inter ((hv.snd.test .origin).compl.inter hw.compl)

theorem level_finite (ht : Tests L) (hv : DefMap L univ V) (W : Set (A × Plane)) (p : A × ℝ) :
    (sliceAt (heights (level V W)) p).Finite := by
  let S := heights {z | (V z).1 = 0}
  have hs : Definable L S := heights_definable (hv.fst.test .origin)
  apply (finite_rim ht hs p).subset
  intro z hz
  exact ⟨hz.1.1, fun he => hz.1.2 (mem_interior_iff_mem_nhds.mp he)⟩

private theorem bounded_union {ι Y : Type} [Fintype ι] (F : ι → Set Y)
    (h : ∀ i, (F i).Subsingleton) : (⋃ i, F i).encard ≤ Fintype.card ι := by
  classical
  have ho (s : Finset ι) : (⋃ i ∈ s, F i).encard ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,Finset.set_biUnion_insert,Nat.cast_add,Nat.cast_one,add_comm]
      exact (encard_union_le _ _).trans (add_le_add (encard_le_one_iff_subsingleton.mpr (h i)) ih)
  simpa using ho Finset.univ

theorem depth_of_crossings (ht : Tests L) (hv : DefMap L univ V)
    (ha : ∀ a, Regular (fun z => V (a,z))) (hw : Definable L W) :
    ∃ n, ∀ (a : A) (H : Set Plane), Disjoint H (sliceAt W a) → ∀ (γ : ℝ → Plane) (t : ℝ),
      Segment (fun z => V (a,z)) H γ 0 t → InjOn γ (Ioo 0 t) →
      (∀ S, Geometry.TransversePiece (fun z => V (a,z)) S → Disjoint S (sliceAt W a) →
        (∀ x ∈ S, (V (a,x)).1 = 0) → (γ '' Ioo 0 t ∩ S).Subsingleton) →
      Bounded (fun z => V (a,z)) H γ t n := by
  classical
  obtain ⟨D⟩ := bands ht hv (level_definable hv hw) (level_finite ht hv W)
  let _ := Fintype.ofFinite D.Index
  refine ⟨2*(Fintype.card D.Index+2),fun a H hd γ t h hi hs => ?_⟩
  let X := fun z => V (a,z)
  let F := fun i => D.arc i a
  let K := fun i => {u ∈ Ioo 0 t | γ u ∈ F i}
  have hmeet (i) : (γ '' Ioo 0 t ∩ F i).Subsingleton := by
    rcases D.shape i a with hu | ⟨hu,_⟩
    · exact (hu.image _).anti inter_subset_right
    have hx (z) (hz : z ∈ F i) : (X z).1 = 0 := (D.subset i a hz).1.1
    have hy (z) (hz : z ∈ F i) : (X z).2 ≠ 0 := (D.subset i a hz).2.1
    have htr : Geometry.TransversePiece X (F i) := by
      apply hu.transverse
      intro u h'
      have hm : path (fun v => D.F i (a,v)) u ∈ F i := mem_image_of_mem _ h'
      unfold testDet det vector
      simp only [hx _ hm,zero_mul,mul_one,zero_sub,neg_ne_zero]
      exact hy _ hm
    exact hs _ htr (Set.disjoint_left.mpr (fun _ hz => (D.subset i a hz).2.2)) hx
  have hk (i) : (K i).Subsingleton := by
    intro u hu v hv'
    exact hi hu.1 hv'.1 (hmeet i ⟨mem_image_of_mem _ hu.1,hu.2⟩ ⟨mem_image_of_mem _ hv'.1,hv'.2⟩)
  have hsub : {u ∈ Ioo 0 t | γ u ∈ turning X} ⊆ ⋃ i, K i := by
    rintro u ⟨hu,hx⟩
    have hy : (X (γ u)).2 ≠ 0 :=
      fun he => h.regular _ (Ioo_subset_Icc_self hu) (Prod.ext hx.1 he)
    have hf : γ u ∈ sliceAt (level V W) a := ⟨hx,hy,Set.disjoint_left.mp hd (h.inside _ hu)⟩
    rw [D.union a] at hf
    obtain ⟨i,hf'⟩ := mem_iUnion.mp hf
    exact mem_iUnion_of_mem i ⟨hu,hf'⟩
  exact bounded_of_cuts h (ha a) ((encard_mono hsub).trans (bounded_union K hk))

theorem first_depth (ht : Tests L) (hv : DefMap L univ V)
    (ha : ∀ a, Regular (fun z => V (a,z))) (hw : Definable L W) :
    ∃ n, ∀ (a : A) (H : Set Plane) (γ : ℝ → Plane) (t : ℝ),
      IsPreconnected (sliceAt W a) → Disjoint H (sliceAt W a) →
      γ 0 ∈ sliceAt W a → γ t ∈ sliceAt W a →
      Segment (fun z => V (a,z)) H γ 0 t → Bounded (fun z => V (a,z)) H γ t n := by
  obtain ⟨n,hn⟩ := depth_of_crossings ht hv ha hw
  refine ⟨n,fun a H γ t hc hd h₀ h₁ h => hn a H hd γ t h (inj_open h (ha a) h₀ hd) ?_⟩
  exact fun _ ht hs _ => single h (ha a) hc h₀ h₁ hd ht hs

end Speissegger.COne
