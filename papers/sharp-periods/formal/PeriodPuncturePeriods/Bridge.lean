module

public import PeriodPuncturePeriods.Chart
public import PeriodPuncturePeriods.Annulus

@[expose] public section

/-!
# A zero circle period reconciles the primitives on both components
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]

variable {i : Fin n} {D : Set ℂ} (hd : IsOpen D) (hc : Convex ℝ D)
  (he : ∀ j,a j∈D → j=i) {u : Arc (Line a) → G} (h : Closed u)
variable {v w : Line a → G} (s : Radius a i) (hs : In (cut a D) s.loop)
  (p : On (cut a (D∩up (a i))) u v) (q : On (cut a (D∩down (a i))) u w)
include h hs p q

theorem bridge (z : u s.loop=0) :
    v (s.loop (first 1))-w (s.loop (first 1))=v (s.loop 0)-w (s.loop 0) := by
  have c := (h.halves s.loop).trans z
  rw [p (s.loop.comp first) (fun t => ⟨hs _,s.positive_side t⟩),
    q (s.loop.comp last) (fun t => ⟨hs _,s.negative_side t⟩)] at c
  simp only [ContinuousMap.comp_apply,first_zero,last_one,← PathCocycles.midpoint,s.returns] at c
  exact sub_eq_sub_iff_sub_eq_sub.mp ((eq_neg_of_add_eq_zero_left c).trans (neg_sub _ _))

include hc he

theorem agrees (z : u s.loop=0) (x : Line a)
    (hx : x∈cut a (D∩up (a i)) ∩ cut a (D∩down (a i))) :
    v x-w x=v (s.loop 0)-w (s.loop 0) := by
  have k : x.val.re≠(a i).re := by
    have a' : x.val∈up (a i)∩down (a i) := ⟨hx.1.2,hx.2.2⟩
    rw [overlap] at a'
    exact a'
  have compare (U : Set ℂ) (e : Convex ℝ U) (r : ∀ y∈U,y.re≠(a i).re)
      (t : I) (ht : (s.loop t).val∈U) (j : x.val∈U) :
      v x-w x=v (s.loop t)-w (s.loop t) := by
    have c := joined (hc.inter e) (no_pole he (fun m => r _ m rfl))
      (x:=s.loop t) (y:=x) ⟨hs _,ht⟩ ⟨hx.1.1,j⟩
    apply p.difference q
    exact c.mono fun y hy => ⟨⟨hy.1,.inl (r _ hy.2)⟩,⟨hy.1,.inl (r _ hy.2)⟩⟩
  rcases lt_or_gt_of_ne k with b | b
  · exact (compare _ (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (a i).re)
      (fun _ e => ne_of_lt e) _ s.west b).trans (bridge h s hs p q z)
  exact compare _ (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (a i).re)
    (fun _ e => ne_of_gt e) _ s.east b


end SharpPeriods.PuncturePeriods
