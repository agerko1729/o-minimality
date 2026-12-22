module

public import Speissegger.COne.Subsegment
public import Speissegger.COne.SphereReturns
public import Speissegger.Recovery.SphereBounds
public import Speissegger.Recovery.SphereReports

@[expose] public section

/-! # Depth of ordered spherical passages for partially regular fields -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Sphere Speissegger.Sphere.Itinerary

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {H U : Set (A × Space)}
  {E : Set (A × Pair)} {bs : List (Block A)} {b : Block A}

theorem ProjectedData.reports_definable (hV : ProjectedData V)
    (hh : Definable sourceAtoms H) (k : ℕ) : Definable sourceAtoms (reports univ V H k) := by
  let C := {w : (A × Space) × Ends | w.1 ∈ univ ×ˢ globe} ∩ Returns.chains (projected univ V) (painted H) k
  have hC : Definable sourceAtoms C :=
    (DefMap.var.fst.test (surface_definable .full)).inter
      (Recovery.global_chains hV.monotone (painted_definable hh) k)
  have he : reports univ V H k = record '' C := by
    ext ⟨m,x,y⟩
    constructor
    · rintro ⟨hm,n,hn,u,v,hx,hy,h⟩
      refine ⟨((m,n),u,v),⟨⟨hm,hn⟩,?_⟩,Prod.ext rfl (Prod.ext hx hy)⟩
      change Returns.Chain (fun z => projected univ V ((m,n),z)) _ k u v
      rw [projected_eq hm hn]
      exact h
    rintro ⟨⟨⟨b,n⟩,u,v⟩,⟨⟨hm,hn⟩,h⟩,heq⟩
    rw [← heq]
    change Returns.Chain (fun z => projected univ V ((b,n),z)) _ k u v at h
    rw [projected_eq hm hn] at h
    exact ⟨hm,n,hn,u,v,rfl,rfl,h⟩
  rw [he]
  exact (record_definable.restrict hC (subset_univ _)).image

theorem ProjectedData.visit_depth (hV : ProjectedData V)
    (hU : Definable sourceAtoms U) :
    ∃ k, ∀ (a : A) (γ : ℝ → Space) (T s t : ℝ) (H : Set Space),
      let X := fun p => V (a,p)
      let D := sliceAt U a
      Segment X univ γ 0 T → IsClosed (globe \ D) → IsPreconnected (border D) →
      γ 0 ∉ D → γ T ∉ D → 0 ≤ s → t ≤ T → Segment X H γ s t → H ∩ globe ⊆ D →
      Report X H k (γ s) (γ t) := by
  obtain ⟨k,hk⟩ := global_subsegment_depth source_tests hV.regular hV.defined (painted_definable (borders_definable hU))
  refine ⟨k,fun a γ T s t H h ho hc hx hy hs ht hseg hsub => ?_⟩
  let X := fun p => V (a,p)
  let D := sliceAt U a
  have hi : MapsTo γ (Ioo s t) D :=
    fun _ hr => hsub ⟨hseg.inside _ hr,hseg.surface (Ioo_subset_Icc_self hr)⟩
  obtain ⟨u,v,_,hus,htv,_,hu,hv,hfull⟩ := extend_visit h ho hx hy hs hseg.lt ht hi
  obtain ⟨n,hn,hmiss,hconn⟩ := hfull.good_frame hc (border_globe D)
  let S := paint n ⁻¹' border D
  let f := fun t => read n (γ t)
  have he (r : ℝ) (hr : r ∈ Icc u v) : paint n (f r) = γ r :=
    paint_read hn ⟨hfull.surface hr,fun he => hmiss ⟨r,hr,he⟩⟩
  have htime : Icc s t ⊆ Icc u v := Icc_subset_Icc hus htv
  have hmiss' : pole n ∉ γ '' Icc s t := fun h => hmiss (image_mono htime h)
  have h₀ : f u ∈ S := by change paint n (f u) ∈ border D; rwa [he _ (left_mem_Icc.mpr hfull.lt.le)]
  have h₁ : f v ∈ S := by change paint n (f v) ∈ border D; rwa [he _ (right_mem_Icc.mpr hfull.lt.le)]
  have hd : Disjoint (paint n ⁻¹' D) S := Set.disjoint_left.mpr fun _ hz hw => hw.2 hz
  have hd' : Disjoint (paint n ⁻¹' H) S := Set.disjoint_left.mpr
    fun y hz hw => hw.2 (hsub ⟨hz,(paint_visible hn y).1⟩)
  have hp := hk (a,n) (paint n ⁻¹' D) (paint n ⁻¹' H) f u v s t
  rw [projected_eq (mem_univ a) hn] at hp
  have hfull' := read_segment hn (hV.tangent _) hfull hmiss
  have hseg' := read_segment hn (hV.tangent _) hseg hmiss'
  have hchain := hp hconn hd hfull' h₀ h₁ hus htv hd' hseg'
  exact ⟨n,hn,f s,f t,he _ (htime (left_mem_Icc.mpr hseg.lt.le)),
    he _ (htime (right_mem_Icc.mpr hseg.lt.le)),hchain⟩

theorem ProjectedData.block_depth (hV : ProjectedData V)
    (hu : Definable sourceAtoms b.ambient) (hsuit : Suitable V E b) : ∃ n, Depth V E b n := by
  obtain ⟨n,hn⟩ := hV.visit_depth hu
  refine ⟨n,fun a γ T s t hγ he hs hst ht hx hi hy => ?_⟩
  let X := fun p => V (a,p)
  have hseg : Segment X (sliceAt b.inside a) γ s t :=
    ⟨hst,fun _ hz => hγ.deriv _ (Icc_subset_Icc hs ht hz),
      fun _ hz => hγ.regular _ (Icc_subset_Icc hs ht hz),hi,fun _ hz => hγ.surface (Icc_subset_Icc hs ht hz)⟩
  rcases hsuit a _ _ he with ⟨p,hp,i,hu⟩ | ⟨ho,hc,h₀,h₁,hsub⟩
  · have hq (q) (hq : q ∈ Icc s t) :
        γ q ∈ visible p ∧ Geometry.axis i (chartField p X (read p (γ q))) ≠ 0 := by
      apply hu _ (hseg.surface hq)
      rcases hq.1.eq_or_lt with rfl | hl
      · exact .inl (.inl hx)
      rcases hq.2.eq_or_lt with rfl | hr
      · exact .inr hy
      exact .inl (.inr (hi _ ⟨hl,hr⟩))
    have hmiss : pole p ∉ γ '' Icc s t := by rintro ⟨q,hq',heq⟩; exact (hq _ hq').1.2 heq
    have hk := (read_segment hp (hV.tangent _) hseg hmiss).leg i (fun q hq' => (hq _ hq').2)
    exact ⟨p,hp,_,_,paint_read hp (hq _ (left_mem_Icc.mpr hst.le)).1,
      paint_read hp (hq _ (right_mem_Icc.mpr hst.le)).1,hk.chain n⟩
  exact hn a γ T s t _ hγ ho hc h₀ h₁ hs ht hseg hsub

theorem ProjectedData.itinerary_depth (hV : ProjectedData V)
    (hu : ∀ b ∈ bs, Definable sourceAtoms b.ambient) (hs : ∀ b ∈ bs, Suitable V E b) :
    ∃ n, ∀ b ∈ bs, Depth V E b n := by
  induction bs with
  | nil => exact ⟨0,by simp⟩
  | cons b bs ih =>
    obtain ⟨n,hn⟩ := hV.block_depth (hu b (by simp)) (hs b (by simp))
    obtain ⟨m,hm⟩ := ih (fun k hk => hu k (List.mem_cons_of_mem _ hk))
      (fun k hk => hs k (List.mem_cons_of_mem _ hk))
    refine ⟨max n m,fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hn.mono (le_max_left _ _)
    exact (hm _ hk).mono (le_max_right _ _)

end Speissegger.COne.Spherical
