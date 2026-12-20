module

public import PeriodPathCocycles.Open

@[expose] public section

/-!
# Gluing two primitives and measuring the discrepancy on the overlap
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


variable {s t : Set X} {u : Arc X → G} {v w : X → G}

def Exact (s : Set X) (u : Arc X → G) := ∃ v, On s u v

theorem On.mono (h : On t u v) (e : s⊆t) : On s u v :=
  fun p a => h p fun i => e (a i)

theorem Exact.mono (h : Exact t u) (e : s⊆t) : Exact s u :=
  ⟨_,h.choose_spec.mono e⟩

theorem On.difference (a : On s u v) (b : On t u w) {x y : X} (r : JoinedIn (s∩t) x y) :
    v y-w y=v x-w x := by
  obtain ⟨p,hp⟩ := r
  have eq := (a p.toContinuousMap fun i => (hp i).1).symm.trans (b p.toContinuousMap fun i => (hp i).2)
  change v (p 1)-v (p 0)=w (p 1)-w (p 0) at eq
  rw [p.source,p.target] at eq
  exact sub_eq_sub_iff_sub_eq_sub.mp eq

theorem Closed.glue (h : Closed u) (hs : IsOpen s) (ht : IsOpen t) (a : On s u v) (b : On t u w)
    (e : ∀ x∈s∩t,∀ y∈s∩t,v x-w x=v y-w y) : Exact (s∪t) u := by
  classical
  have k : ∃ g,∀ x∈s∩t,v x=w x+g := by
    rcases (s∩t).eq_empty_or_nonempty with e | ⟨z,hz⟩
    · exact ⟨0,fun x hx => (by rw [e] at hx;exact hx.elim)⟩
    exact ⟨v z-w z,fun x hx => sub_eq_iff_eq_add'.mp (e x hx z hz)⟩
  obtain ⟨g,hg⟩ := k
  let f := fun x => if x∈s then v x else w x+g
  have vs : ∀ x∈s,f x=v x := fun x hx => ite_eq_left hx
  have wt : ∀ x∈t,f x=w x+g := by
    intro x hx
    by_cases h' : x∈s
    · exact (vs x h').trans (hg x ⟨h',hx⟩)
    exact ite_eq_right h'
  refine ⟨f,h.cover ?_⟩
  rintro x (hx | hx)
  · refine ⟨s,hs.mem_nhds hx,fun p hp => ?_⟩
    rw [vs _ (hp 1).1,vs _ (hp 0).1,a p (fun i => (hp i).1)]
  refine ⟨t,ht.mem_nhds hx,fun p hp => ?_⟩
  rw [wt _ (hp 1).1,wt _ (hp 0).1,b p (fun i => (hp i).1),add_sub_add_right_eq_sub]

theorem Closed.union (h : Closed u) (hs : IsOpen s) (ht : IsOpen t)
    (r : ∀ x∈s∩t,∀ y∈s∩t,JoinedIn (s∩t) x y) (a : Exact s u) (b : Exact t u) :
    Exact (s∪t) u :=
  h.glue hs ht a.choose_spec b.choose_spec fun x hx y hy =>
    a.choose_spec.difference b.choose_spec (r y hy x hx)


end SharpPeriods.PathCocycles
