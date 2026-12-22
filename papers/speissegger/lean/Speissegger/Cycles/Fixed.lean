module

public import Speissegger.Cycles.Shadow
public import Speissegger.Cycles.Maps

@[expose] public section

/-! # Isolated scalar fixed points and isolated geometric orbits -/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {X : Plane → Plane} {O S C : Set Plane} {x : Plane}

def Separate (X : Plane → Plane) (O S : Set Plane) (x : Plane) :=
  ∀ᶠ u in 𝓝 x.1, ∀ z ∈ S, z.1 = u → periodicWithin X O z z → z = x

theorem separate_iff (ho : IsOpen O) (ha : AnalyticOnNhd ℝ X O) (hr : Represents X O) (hu : Unique X O)
    (ht : Section X S) (hs : ∀ C, IsPeriodicOrbit X C → C ⊆ O → (C ∩ S).Subsingleton)
    (hC : IsPeriodicOrbit X C) (hco : C ⊆ O) (hx : x ∈ C) (hx' : x ∈ S) :
    Separate X O S x ↔ IsLimitCycle X C := by
  constructor
  · intro h
    let W := {z : Plane | ∀ w ∈ S, w.1 = z.1 → periodicWithin X O w w → w = x}
    have hW : W ∈ 𝓝 x := continuous_fst.continuousAt h
    let U := {z ∈ O | ∀ D, IsPeriodicOrbit X D → D ⊆ O → z ∈ D → D = C}
    have hU : C ⊆ interior U := by
      intro p hp
      have hnear := shadow ha ht hx' isOpen_univ hW (follows hr hC hco hp hx (subset_univ _))
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hnear,ho.mem_nhds (hco hp)] with z hz hm
      refine ⟨hm,fun D hD hsub hmem => ?_⟩
      obtain ⟨w,⟨hw,hws⟩,he,_⟩ := hz D hD hsub hmem
      have hxe := he w hws rfl ⟨D,hD,hsub,hw,hw⟩
      exact hu _ hD hsub _ hC hco ⟨x,hxe ▸ hw,hx⟩
    refine ⟨hC,interior U,isOpen_interior,hU,fun D hD hd => ?_⟩
    obtain ⟨p,hp⟩ := hD.isConnected.nonempty
    exact (interior_subset (hd hp)).2 D hD (fun _ hz => (interior_subset (hd hz)).1) hp
  rintro ⟨_,U,hU,hsub,huniq⟩
  have hh := shadow ha ht hx' hU univ_mem (follows hr hC hco hx hx hsub)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ S → periodicWithin X O z z → z = x := by
    filter_upwards [hh] with z hz
    rintro hw ⟨D,hD,hdo,hm,_⟩
    obtain ⟨p,hp,_,hpath⟩ := hz D hD hdo hm
    have he := hs _ hD hdo hp ⟨hm,hw⟩
    rw [he] at hpath
    obtain ⟨_,_,hc,_⟩ := hr _ hD hdo z hm
    have hn : X z ≠ 0 := hc.start ▸ hc.seg.regular _ (left_mem_Icc.mpr hc.seg.lt.le)
    obtain ⟨E,hE,he,hz⟩ := hpath.closed hn
    exact hs _ hC hco ⟨huniq E hE (he.trans inter_subset_left) ▸ hz,hw⟩ ⟨hx,hx'⟩
  exact (ht.abscissa hx' hnear).mono fun _ h z hz he hper => h z hz he hz hper

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {B : Set A} {a : A}

def IsolatedFixed (G : Set (A × ℝ × ℝ)) (a : A) (u : ℝ) :=
  (a,u,u) ∈ G ∧ ∀ᶠ v in 𝓝 u, (a,v,v) ∈ G → v = u

namespace Sections
variable (K : Sections V B O) (i : Fin K.count)

theorem scalar_fixed (hr : ∀ a ∈ B, Represents (field V a) O) {u : ℝ} :
    (a,u,u) ∈ K.scalar i ↔ ∃ x, (a,x) ∈ K.W i ∧ x.1 = u ∧ periodicWithin (field V a) O x x := by
  constructor
  · intro h
    obtain ⟨x,y,hg,hx,hy⟩ := (K.scalar_iff i _ _).mp h
    have he : x = y := (K.transverse i a (K.inside i hg.1).1).project hg.1 hg.2.1 (hx.trans hy.symm)
    subst y
    exact ⟨x,hg.1,hx,((K.fixed i hr).mp hg).2.2⟩
  rintro ⟨x,hx,rfl,hp⟩
  exact (K.scalar_graph i hx hx).mpr ((K.fixed i hr).mpr ⟨hx,(K.inside i hx).1,hp⟩)

theorem selected_iff (ho : IsOpen O) (h : Access V B O) (hr : ∀ a ∈ B, Represents (field V a) O)
    (hu : ∀ a ∈ B, Unique (field V a) O) :
    (a,x) ∈ K.selected i ↔ (a,x) ∈ K.W i ∧ IsolatedFixed (K.scalar i) a x.1 := by
  refine and_congr_right fun hw => ?_
  have ha : a ∈ B := (K.inside i hw).1
  have hs := K.transverse i a ha
  have hf : (∀ᶠ v in 𝓝 x.1, (a,v,v) ∈ K.scalar i → v = x.1) ↔
      Separate (field V a) O (sliceAt (K.W i) a) x := by
    constructor
    · intro hh
      filter_upwards [hh] with v hv
      intro z hz he hp
      exact hs.project hz hw (he.trans (hv ((K.scalar_fixed i hr).mpr ⟨z,hz,he,hp⟩)))
    intro hh
    filter_upwards [hh] with v hv
    intro he
    obtain ⟨z,hz,he,hp⟩ := (K.scalar_fixed i hr).mp he
    exact he.symm.trans (congrArg Prod.fst (hv z hz he hp))
  have hj (C) (hC : IsPeriodicOrbit (field V a) C) (hco : C ⊆ O) (hx : x ∈ C) :=
    separate_iff ho (h.rules.analytic a ha) (hr a ha) (hu a ha) hs
      (fun D hD hsub => K.once a ha _ hD hsub i) hC hco hx hw
  constructor
  · rintro ⟨ha,C,hl,hco,hx,_⟩
    exact ⟨(K.scalar_fixed i hr).mpr ⟨x,hw,rfl,C,hl.1,hco,hx,hx⟩,hf.mpr ((hj C hl.1 hco hx).mpr hl)⟩
  rintro ⟨hfix,hi⟩
  have hh := (K.fixed i hr).mp ((K.scalar_graph i hw hw).mp hfix)
  obtain ⟨_,C,hC,hco,hx,_⟩ := hh.2
  exact ⟨ha,C,(hj C hC hco hx).mp (hf.mp hi),hco,hx,hx⟩

end Sections
end Speissegger.Cycles
