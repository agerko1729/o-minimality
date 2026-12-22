module

public import Speissegger.Intrinsic.Agreement
public import Speissegger.Recovery.SphereGraphs

@[expose] public section

/-! # Intrinsic dependence of spherical itinerary predicates -/

noncomputable section
open Set Dulac Hilbert16 DulacOmin

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {X Y : Space → Space} {n : Space}

theorem chart_agree (h : EqOn X Y globe) (hn : n ∈ globe) : chartField n X = chartField n Y := by
  funext z
  unfold chartField
  rw [h (paint_visible hn _).1]

theorem Report.agree {H : Set Space} {x y : Space} {k : ℕ}
    (h : Report X H k x y) (he : EqOn X Y globe) : Report Y H k x y := by
  obtain ⟨n,hn,u,v,hx,hy,h⟩ := h
  rw [chart_agree he hn] at h
  exact ⟨n,hn,u,v,hx,hy,h⟩

variable {A : Type} {B : Set A} {U V : A × Space → Space}
  {E : Set (A × Pair)} {S : Set (A × Space)} {b : Block A} {bs : List (Block A)} {k : ℕ}

def Agree (U V : A × Space → Space) :=
  ∀ m, EqOn (fun z => U (m,z)) (fun z => V (m,z)) globe

theorem Agree.symm (h : Agree U V) : Agree V U := fun a => (h a).symm

theorem Suitable.agree (h : Suitable U E b) (he : Agree U V) : Suitable V E b := by
  intro a x y hp
  rcases h a x y hp with ⟨n,hn,i,hi⟩ | h
  · rw [chart_agree (he a) hn] at hi
    exact .inl ⟨n,hn,i,hi⟩
  exact .inr h

theorem Depth.agree (h : Depth U E b k) (he : Agree U V) : Depth V E b k := by
  intro a γ T s t _ hγ hp hs hst ht hx hi hy
  exact (h a γ T s t (hγ.agree (he a).symm) hp hs hst ht hx hi hy).agree (he a)

theorem graph_agree (h : Agree U V) : graph U E bs = graph V E bs := by
  ext ⟨a,x,y⟩
  constructor
  · rintro ⟨he,t,γ,hγ,h₀,h₁,htrack⟩
    exact ⟨he,t,γ,hγ.agree (h a),h₀,h₁,htrack⟩
  rintro ⟨he,t,γ,hγ,h₀,h₁,htrack⟩
  exact ⟨he,t,γ,hγ.agree (h a).symm,h₀,h₁,htrack⟩

theorem firstGraph_agree (h : Agree U V) : firstGraph U E bs S = firstGraph V E bs S := by
  rw [firstGraph_eq,firstGraph_eq,graph_agree h]

end Speissegger.Sphere.Itinerary
