module

public import Speissegger.Frechet.Split
public import DulacOmin.ReturnPeriodic

@[expose] public section

/-! # Geometric periodic orbits and one physical circuit -/

noncomputable section
open Set Dulac Hilbert16 DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles

set_option autoImplicit false

variable {X : Plane → Plane} {O C H : Set Plane} {x : Plane} {η : ℝ → Plane} {T : ℝ}

/-- A regular positive-time loop making its first return to its
starting point. -/
structure Circuit (X : Plane → Plane) (O : Set Plane) (x : Plane) (η : ℝ → Plane) (T : ℝ) : Prop where
  seg : Segment X (O \ {x}) η 0 T
  mem : x ∈ O
  start : η 0 = x
  stop : η T = x

theorem Circuit.maps (h : Circuit X O x η T) : MapsTo η (Icc 0 T) O :=
  Recovery.segment_maps h.seg (h.start.symm ▸ h.mem) (h.stop.symm ▸ h.mem) sdiff_subset

theorem Circuit.orbit (h : Circuit X O x η T) : IsPeriodicOrbit X (η '' Icc 0 T) := by
  have he := h.stop.trans h.start.symm
  have hi : η '' Icc 0 T = η '' Ico 0 T := by
    refine Subset.antisymm ?_ (image_mono Ico_subset_Icc_self)
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.2.eq_or_lt with rfl | hl
    · exact ⟨0,left_mem_Ico.mpr h.seg.lt,he.symm⟩
    exact ⟨s,⟨hs.1,hl⟩,rfl⟩
  rw [hi]
  exact periodicOrbit_of_closed h.seg.lt he h.seg.deriv (h.seg.regular _ (left_mem_Icc.mpr h.seg.lt.le))

theorem Circuit.starts (h : Circuit X O x η T) : x ∈ η '' Icc 0 T :=
  ⟨0,left_mem_Icc.mpr h.seg.lt.le,h.start⟩

def Represents (X : Plane → Plane) (O : Set Plane) :=
  ∀ C, IsPeriodicOrbit X C → C ⊆ O → ∀ x ∈ C,
    ∃ T η, Circuit X O x η T ∧ η '' Icc 0 T = C

theorem represents_global (hv : ContDiff ℝ 1 X) : Represents X O := by
  intro C hC hsub x hx
  obtain ⟨T,η,h,h₀,h₁,_⟩ := (orbit_iff_marked hv).mp (show SameOrbit X x x from ⟨C,hC,hx,hx⟩)
  have hc : Circuit X univ x η T :=
    ⟨⟨h.lt,h.deriv,h.regular,fun s hs => ⟨mem_univ _,h.inside s hs⟩⟩,mem_univ _,h₀,h₁⟩
  have he := hc.orbit.eq_of_meet hC hv.locallyLipschitz ⟨x,hc.starts,hx⟩
  refine ⟨T,η,⟨⟨h.lt,h.deriv,h.regular,?_⟩,hsub hx,h₀,h₁⟩,he⟩
  exact fun s hs => ⟨hsub (he ▸ mem_image_of_mem η (Ioo_subset_Icc_self hs)),h.inside s hs⟩

theorem Circuit.excludes_line (h : Circuit X O x η T) (ha : ∀ z, AnalyticAt ℝ X z) :
    ¬ ∀ y, (X (x.1,y)).1 = 0 := by
  intro he
  have hz := h.seg.line ha (left_mem_Icc.mpr h.seg.lt.le) (h.start.symm ▸ he)
  obtain ⟨z,⟨s,hs,rfl⟩,hv⟩ := Geometry.stationary h.orbit (Geometry.axis false)
  exact h.seg.regular _ hs (Prod.ext (hz _ hs) hv)

theorem Circuit.travel (h : Circuit X O x η T) (hx : x ∈ H)
    (hs : (η '' Icc 0 T ∩ H).Subsingleton) :
    Segment X (O \ H) η 0 T := by
  refine ⟨h.seg.lt,h.seg.deriv,h.seg.regular,fun q hq => ⟨(h.seg.inside q hq).1,?_⟩⟩
  exact fun hy => (h.seg.inside q hq).2 (hs ⟨mem_image_of_mem _ (Ioo_subset_Icc_self hq),hy⟩ ⟨h.starts,hx⟩)

end Speissegger.Cycles
