module

public import PeriodPuncturePeriods.Bridge

@[expose] public section

/-!
# Vanishing of one circle period gives a primitive around an isolated pole
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]

variable {i : Fin n} {D : Set ℂ} (hd : IsOpen D) (hc : Convex ℝ D)
  (he : ∀ j,a j∈D → j=i) {u : Arc (Line a) → G} (h : Closed u)
theorem cover (a : Fin n → ℂ) (D : Set ℂ) (i : Fin n) :
    cut a D = cut a (D∩up (a i)) ∪ cut a (D∩down (a i)) := by
  unfold cut
  rw [← preimage_union,← inter_union_distrib_left,slit_union]
  exact Set.ext fun x => ⟨fun u => ⟨u,x.2 i⟩,fun u => u.1⟩

include hd hc he h

theorem isolated (a' : Injective a) (s : Radius a i) (z : u s.loop=0) :
    Exact (cut a D) u := by
  by_cases e : a i∈D
  · obtain ⟨⟨v,p⟩,⟨w,q⟩⟩ := charts hd hc he h e
    obtain ⟨r,hr⟩ := Radius.small a a' i (hd.mem_nhds e)
    have u' := agrees hc he h r hr p q ((r.independent s h).trans z)
    rw [cover a D i]
    exact h.glue (cut_open (hd.inter (slit_open _ _))) (cut_open (hd.inter (slit_open _ _)))
      p q fun x hx y hy => (u' x hx).trans (u' y hy).symm
  apply convex h hc
  rintro x hx j rfl
  exact e ((he j hx) ▸ hx)


end SharpPeriods.PuncturePeriods
