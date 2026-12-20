module

public import PeriodPuncturePeriods.Gap
public import PeriodPuncturePeriods.Isolated

@[expose] public section

/-!
# The periods on finitely many circles detect every absolute class
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]


variable {u : Arc (Line a) → G} (h : Closed u) (ha : Injective a)
  (s : ∀ i,Radius a i) (z : ∀ i,u (s i).loop=0)
include h ha z

theorem local_primitive (J : Finset (Fin n)) (D : Set ℂ) (hd : IsOpen D) (hc : Convex ℝ D)
    (hJ : ∀ j,a j∈D → j∈J) : Exact (cut a D) u := by
  classical
  induction J using Finset.strongInduction generalizing D with
  | H J ih =>
    by_cases t : ∃ i∈J,∃ j∈J,i≠j
    · obtain ⟨i,hi,j,hj,e⟩ := t
      obtain ⟨U,V,a',o,p,v,w,d,b,c⟩ := split hd hc (ha.ne e)
      have g (Y : Set ℂ) (f : IsOpen Y) (q : Convex ℝ Y) (z : Y⊆D)
          (k : Fin n) (hk : k∈J) (r : a k∉Y) : Exact (cut a Y) u := by
        apply ih (J.erase k) (Finset.erase_ssubset hk) Y f q
        intro l hl
        exact Finset.mem_erase.mpr ⟨fun e => r (e ▸ hl),hJ l (z hl)⟩
      have x := g U o v (a'.symm ▸ subset_union_left) j hj c
      have y := g V p w (a'.symm ▸ subset_union_right) i hi b
      rw [a']
      exact h.union (cut_open o) (cut_open p)
        (fun _ hx _ hy => joined (v.inter w) d hx hy) x y
    rcases J.eq_empty_or_nonempty with q | ⟨i,hi⟩
    · apply convex h hc
      rintro x hx j rfl
      have p := hJ j hx
      simp [q] at p
    exact isolated hd hc (fun j hj => not_not.mp fun p => t ⟨j,hJ j hj,i,hi,p⟩) h ha (s i) (z i)

theorem primitive : ∃ v,Primitive u v := by
  obtain ⟨v,hv⟩ := local_primitive h ha s z Finset.univ univ isOpen_univ convex_univ
    (fun _ _ => Finset.mem_univ _)
  exact ⟨v,fun p => hv p (fun _ => mem_univ _)⟩


end SharpPeriods.PuncturePeriods
