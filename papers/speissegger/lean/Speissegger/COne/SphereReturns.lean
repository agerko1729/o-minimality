module

public import Speissegger.COne.SphereProjection
public import Speissegger.COne.Global
public import Speissegger.Recovery.SphereReturns

@[expose] public section

/-!
# Global spherical C¹ first returns

A moving frame is quantified only after the planar
depth bound has been made uniform. No particular pole
has to work for every section and trajectory.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Sphere

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {D W H : Set (A × Space)}

structure ProjectedData (V : A × Space → Space) : Prop where
  tangent : ∀ a, Tangent (fun z => V (a,z))
  defined : DefMap sourceAtoms univ (projected univ V)
  regular : ∀ p, Regular (fun z => projected univ V (p,z))
  monotone : Recovery.MonotoneFamily sourceAtoms (projected univ V)

theorem projected_data (h : SubanalyticCoverage) (hv : Subanalytic.Global (graphOn D V))
    (hr : RegularDomain D V) : ProjectedData (D.indicator V) := by
  obtain ⟨hq,hdef⟩ := global_indicator Projects.finite hv
  exact ⟨hr.extended_tangent,projected_definable hdef,hr.projected,
    h.monotone (respects_projected hq) hr.projected (projected_definable hdef)⟩

theorem ProjectedData.evidence_definable (hp : ProjectedData V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H) (k : ℕ) :
    Definable sourceAtoms (evidence univ V W H k) := by
  let p := DefMap.var (T := sourceAtoms) (X := ((A × Space) × Ends) × Plane)
  let x := p.fst.fst
  have hw' := painted_definable hw
  have he := Recovery.witnessed_definable hp.monotone (painted_definable hh) k
  exact (x.test (surface_definable .full)).inter
    (((x.pair p.fst.snd.fst).test hw').inter (((x.pair p.fst.snd.snd).test hw').inter he))

theorem ProjectedData.evidence_complete (hp : ProjectedData V) (hw : Definable sourceAtoms W)
    (hs' : ∀ w ∈ W, w.2 ∈ globe) (hc : ∀ a, IsPreconnected (sliceAt W a))
    (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    ∃ k, markedReturns V W H = register '' evidence univ V W H k := by
  obtain ⟨k,hk⟩ := COne.witnessed_complete source_tests hp.defined hp.regular (painted_definable hw)
  refine ⟨k,Subset.antisymm ?_ (evidence_sound (fun a _ => hp.tangent a) k)⟩
  rintro ⟨⟨m,x,y⟩,z⟩ ⟨hx,hy,t,γ,hγ,rfl,rfl,s,hs,rfl⟩
  have hm : m ∈ (univ : Set A) := mem_univ _
  obtain ⟨n,hn,hmiss,hconn⟩ := hγ.good_frame (hc m) (fun _ hz => hs' _ hz)
  let f := fun t => read n (γ t)
  have heq (u) (hu : u ∈ Icc 0 t) : paint n (f u) = γ u :=
    paint_read hn ⟨hγ.surface hu,fun heq => hmiss ⟨u,hu,heq⟩⟩
  have h₀ := heq _ (left_mem_Icc.mpr hγ.lt.le)
  have h₁ := heq _ (right_mem_Icc.mpr hγ.lt.le)
  have hx' : ((m,n),f 0) ∈ painted W := by change (m,paint n (f 0)) ∈ W; rwa [h₀]
  have hy' : ((m,n),f t) ∈ painted W := by change (m,paint n (f t)) ∈ W; rwa [h₁]
  have hmark : Returns.Marked (fun w => projected univ V ((m,n),w)) (sliceAt (painted H) (m,n))
      (f 0) (f t) (f s) := by
    rw [projected_eq hm hn]
    exact ⟨t,f,read_segment hn (hp.tangent m) hγ hmiss,rfl,rfl,s,hs,rfl⟩
  have hcert := hk (painted H) (m,n) _ _ _ hconn ((hd m).preimage (paint n)) hx' hy' hmark
  exact ⟨(((m,n),f 0,f t),f s),⟨⟨hm,hn⟩,hx',hy',hcert⟩,by simp only [register,h₀,h₁,heq _ hs]⟩

theorem ProjectedData.marks (hp : ProjectedData V) (hw : Definable sourceAtoms W)
    (hh : Definable sourceAtoms H) (hs : ∀ w ∈ W, w.2 ∈ globe)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (markedReturns V W H) := by
  obtain ⟨k,hk⟩ := hp.evidence_complete hw hs hc hd
  rw [hk]
  exact (register_definable.restrict (hp.evidence_definable hw hh k) (subset_univ _)).image

theorem marks_on (h : SubanalyticCoverage)
    (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : ∀ w ∈ W, w.2 ∈ globe) (hc : ∀ a, IsPreconnected (sliceAt W a))
    (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (markedReturns V (W ∩ D) (H ∩ D)) := by
  rw [← marks_domain]
  exact (projected_data h hv hr).marks hw hh hs hc hd

theorem returns_on (h : SubanalyticCoverage)
    (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : ∀ w ∈ W, w.2 ∈ globe) (hc : ∀ a, IsPreconnected (sliceAt W a))
    (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (returns V (W ∩ D) (H ∩ D)) :=
  returns_of_marks (marks_on h hv hr hw hh hs hc hd)

end Speissegger.COne.Spherical
