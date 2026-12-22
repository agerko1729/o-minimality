module

public import Speissegger.CycleAnswer.Fields

@[expose] public section

/-!
# Matching the literal oriented comparison and the physical segment

The two end limits of the reference can be singular. The arc
itself is a positive portion of a regular first return to its
own starting point. The obstacle acts on the whole period.
-/

noncomputable section
open Set DulacOmin
namespace Speissegger.CycleQuestion
open Question

set_option autoImplicit false

variable {A : Type}

theorem plane_arcs (V : A × Plane → Plane) (g : A → ℝ → Plane) (S : Set (A × Plane)) :
    arcs V univ FamilyQuestion.distance g S = Cycles.loopArcs Frechet.Gauge.euclidean V univ univ g S := by
  ext ⟨⟨a,x,z⟩,e⟩
  rw [Cycles.loopArcs_iff]
  constructor
  · rintro ⟨T,η,⟨hT,hd,hr,hi,hg⟩,hx,hy,q,hq,hz,hf⟩
    refine ⟨mem_univ _,T,η,?_,fun t ht => (hi t ht).2,q,hq,hz,(FamilyQuestion.follows_iff ..).mp hf⟩
    exact ⟨⟨hT,hd,hr,fun t ht => ⟨mem_univ _,(hi t ht).1⟩⟩,mem_univ _,hx,hy⟩
  rintro ⟨_,T,η,h,hs,q,hq,hz,hf⟩
  exact ⟨T,η,⟨h.seg.lt,h.seg.deriv,h.seg.regular,fun t ht => ⟨(h.seg.inside t ht).2,hs t ht⟩,
    fun _ _ => mem_univ _⟩,h.start,h.stop,q,hq,hz,(FamilyQuestion.follows_iff ..).mpr hf⟩

theorem sphere_follows (γ η : ℝ → Space) (T e : ℝ) :
    follows chord γ η T e ↔ SphereCycles.Close SphereCycles.Gauge.chordal γ η T e := by
  simp only [follows,chord,SphereCycles.Close,SphereCycles.Gauge.chordal_dist]
  constructor
  · rintro ⟨f,hc,hm,h₀,h₁,hd⟩
    exact ⟨f,⟨zero_lt_one,hc,hm,h₀,h₁⟩,hd⟩
  rintro ⟨f,h,hd⟩
  exact ⟨f,h.cont,h.inc,h.start,h.stop,hd⟩

theorem sphere_arcs (V : A × Space → Space) (g : A → ℝ → Space) (S : Set (A × Space)) :
    arcs V sphere chord g S = SphereCycles.loopArcs SphereCycles.Gauge.chordal V univ g S := by
  ext ⟨⟨a,x,z⟩,e⟩
  constructor
  · rintro ⟨T,η,⟨hT,hd,hr,hi,hg⟩,hx,hy,q,hq,hz,hf⟩
    exact ⟨mem_univ _,T,η,⟨⟨hT,hd,hr,fun t ht => (hi t ht).1,hg⟩,hx,hy⟩,
      fun t ht => (hi t ht).2,q,hq,hz,(sphere_follows ..).mp hf⟩
  rintro ⟨_,T,η,h,hs,q,hq,hz,hf⟩
  exact ⟨T,η,⟨h.seg.lt,h.seg.deriv,h.seg.regular,fun t ht => ⟨h.seg.inside t ht,hs t ht⟩,
    h.seg.surface⟩,h.start,h.stop,q,hq,hz,(sphere_follows ..).mpr hf⟩

end Speissegger.CycleQuestion
