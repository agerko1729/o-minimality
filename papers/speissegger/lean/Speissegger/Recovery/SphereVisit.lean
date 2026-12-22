module

public import Speissegger.Recovery.SpherePath
public import Speissegger.Recovery.SphereReturns
public import Speissegger.Recovery.Depth

@[expose] public section

/-!
# Enclosing a short spherical passage by a boundary visit

The ambient set need only be relatively open in the sphere.
Its frontier, taken in the sphere, can have empty interior.
The argument uses no assumption on the itinerary outside this visit.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin Speissegger.Recovery

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {X : Space → Space} {D H : Set Space} {γ : ℝ → Space}
  {u v s t T : ℝ}

def border (D : Set Space) := closure (globe ∩ D) \ D

theorem border_globe (D : Set Space) : border D ⊆ globe :=
  fun _ hp => closure_minimal inter_subset_left globe_compact.isClosed hp.1

theorem extend_visit (h : Segment X univ γ 0 T) (hD : IsClosed (globe \ D))
    (hx : γ 0 ∉ D) (hy : γ T ∉ D) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hi : MapsTo γ (Ioo s t) D) :
    ∃ u v, 0 ≤ u ∧ u ≤ s ∧ t ≤ v ∧ v ≤ T ∧
      γ u ∈ border D ∧ γ v ∈ border D ∧ Segment X D γ u v := by
  have hc : ContinuousOn γ (Icc 0 T) :=
    fun r hr => (h.deriv r hr).continuousAt.continuousWithinAt
  let M := Icc 0 T ∩ γ ⁻¹' (globe \ D)
  have hm : IsCompact M := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hD) inter_subset_left
  obtain ⟨u,⟨hu,hus⟩,hmax⟩ := (hm.inter_right isClosed_Iic).exists_isGreatest
    (show (M ∩ Iic s).Nonempty from ⟨0,⟨⟨le_rfl,h.lt.le⟩,h.surface ⟨le_rfl,h.lt.le⟩,hx⟩,hs⟩)
  obtain ⟨v,⟨hv,htv⟩,hmin⟩ := (hm.inter_right isClosed_Ici).exists_isLeast
    (show (M ∩ Ici t).Nonempty from ⟨T,⟨⟨h.lt.le,le_rfl⟩,h.surface ⟨h.lt.le,le_rfl⟩,hy⟩,ht⟩)
  have huv := (lt_of_le_of_lt hus hst).trans_le htv
  have hj : Icc u v ⊆ Icc 0 T := Icc_subset_Icc hu.1.1 hv.1.2
  have hin : MapsTo γ (Ioo u v) D := by
    intro r hr
    by_contra ho
    have hout : r ∈ M := ⟨hj (Ioo_subset_Icc_self hr),h.surface (hj (Ioo_subset_Icc_self hr)),ho⟩
    rcases le_or_gt r s with hl | hl
    · exact hr.1.not_ge (hmax ⟨hout,hl⟩)
    rcases le_or_gt t r with hh | hh
    · exact hr.2.not_ge (hmin ⟨hout,hh⟩)
    exact ho (hi ⟨hl,hh⟩)
  have hcl (r) (hr : r ∈ Icc u v) : γ r ∈ closure (globe ∩ D) := by
    have hz : r ∈ closure (Ioo u v) := by rwa [closure_Ioo huv.ne]
    exact (h.deriv r (hj hr)).continuousAt.continuousWithinAt.mem_closure hz
      (fun _ hh => ⟨h.surface (hj (Ioo_subset_Icc_self hh)),hin hh⟩)
  exact ⟨u,v,hu.1.1,hus,htv,hv.1.2,
    ⟨hcl _ (left_mem_Icc.mpr huv.le),hu.2.2⟩,
    ⟨hcl _ (right_mem_Icc.mpr huv.le),hv.2.2⟩,
    huv,fun _ hr => h.deriv _ (hj hr),fun _ hr => h.regular _ (hj hr),hin,fun _ hr => h.surface (hj hr)⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {B : Set A} {U : Set (A × Space)} {L : Set Atom}

def borders (U : Set (A × Space)) := {z : A × Space | z.2 ∈ border (sliceAt U z.1)}

theorem borders_definable (hU : Definable L U) : Definable L (borders U) := by
  let p := DefMap.var (T := L) (X := A × Space)
  exact ((p.snd.test globe_definable).inter hU).slice_closure.inter hU.compl

theorem visit_depth (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) (htan : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hU : Definable sourceAtoms U) :
    ∃ k, ∀ (a : A), a ∈ B → ∀ (γ : ℝ → Space) (T s t : ℝ) (H : Set Space),
      let X := fun p => V (a,p)
      let D := sliceAt U a
      Segment X univ γ 0 T → IsClosed (globe \ D) → IsPreconnected (border D) →
      γ 0 ∉ D → γ T ∉ D → 0 ≤ s → t ≤ T → Segment X H γ s t → H ∩ globe ⊆ D →
      Report X H k (γ s) (γ t) := by
  obtain ⟨k,hk⟩ := global_subsegment_depth planar_bound (projected_analytic ha)
    (projected_definable hB hb ha) (painted_definable (borders_definable hU))
  refine ⟨k,fun a hab γ T s t H h ho hc hx hy hs ht hseg hsub => ?_⟩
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
  rw [projected_eq hab hn] at hp
  have hfull' := read_segment hn (htan _ hab) hfull hmiss
  have hseg' := read_segment hn (htan _ hab) hseg hmiss'
  have hchain := hp hconn hd hfull' h₀ h₁ hus htv hd' hseg'
  exact ⟨n,hn,f s,f t,he _ (htime (left_mem_Icc.mpr hseg.lt.le)),
    he _ (htime (right_mem_Icc.mpr hseg.lt.le)),hchain⟩

end Speissegger.Sphere.Itinerary

