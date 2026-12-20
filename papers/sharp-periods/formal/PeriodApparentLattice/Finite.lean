module

public import PeriodApparentDivisor.Theorem

@[expose] public section

/-!
# A common finite lattice for commuting operators
-/

namespace SharpPeriods.ApparentLattice

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Invariant lattices for additive differential operators
-/

section lStable

open scoped Classical
variable (A M : Type) [CommRing A] [AddCommGroup M] [Module A M]

structure Operator where
  act : M →+ M
  slope : A → A
  leibniz : ∀ a x, act (a • x) = slope a • x + a • act x

variable {A M}
namespace Operator
variable (f g : Operator A M) (L : Submodule A M)

def Stable := ∀ x ∈ L, f.act x ∈ L

def inverse : Submodule A M where
  carrier := {x | x ∈ L ∧ f.act x ∈ L}
  zero_mem' := ⟨L.zero_mem,by rw [map_zero]; exact L.zero_mem⟩
  add_mem' hx hy := ⟨L.add_mem hx.1 hy.1,by rw [map_add]; exact L.add_mem hx.2 hy.2⟩
  smul_mem' a x hx := ⟨L.smul_mem _ hx.1, by rw [f.leibniz]; exact L.add_mem (L.smul_mem _ hx.1) (L.smul_mem _ hx.2)⟩

theorem stable_span (s : Set M) (h : ∀ x ∈ s, f.act x ∈ Submodule.span A s) : f.Stable (Submodule.span A s) := by
  have he : Submodule.span A s ≤ f.inverse (Submodule.span A s) :=
    Submodule.span_le.mpr (fun x hx => ⟨Submodule.subset_span hx,h x hx⟩)
  exact fun _ hx => (he hx).2

def hull := Submodule.span A {x | ∃ y ∈ L, ∃ k, f.act^[k] y = x}

theorem stable : f.Stable (f.hull L) := by
  apply f.stable_span
  rintro _ ⟨y,hy,k,rfl⟩
  exact Submodule.subset_span ⟨y,hy,k+1,iterate_succ_apply' ..⟩

theorem le_hull : L ≤ f.hull L := fun x hx => Submodule.subset_span ⟨x,hx,0,rfl⟩

theorem least {P : Submodule A M} (hP : f.Stable P) (hL : L ≤ P) : f.hull L ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,k,rfl⟩
  induction k with
  | zero => exact hL hy
  | succ k ih => rw [iterate_succ_apply']; exact hP _ ih

theorem preserve (h : Function.Commute f.act g.act) (hL : g.Stable L) : g.Stable (f.hull L) := by
  apply g.stable_span
  rintro _ ⟨y,hy,k,rfl⟩
  exact Submodule.subset_span ⟨g.act y,hL _ hy,k,h.iterate_left k y⟩

theorem stable_sup {P Q : Submodule A M} (hp : f.Stable P) (hq : f.Stable Q) : f.Stable (P ⊔ Q) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hp _ ha,_,hq _ hb,rfl⟩
end Operator

end lStable

/-!
## Locally finite cyclic spans persist under commuting operators
-/

section lFinite

open scoped Classical
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
namespace Operator
variable (f g : Operator A M)

def localPart : Submodule A M where
  carrier := {x | ∃ L : Submodule A M, L.FG ∧ f.Stable L ∧ x ∈ L}
  zero_mem' := ⟨⊥,Submodule.fg_bot,by simp [Stable],Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨L,hl,hL,hx⟩ ⟨P,hp,hP,hy⟩
    exact ⟨L⊔P,hl.sup hp,f.stable_sup hL hP,Submodule.mem_sup.mpr ⟨x,hx,y,hy,rfl⟩⟩
  smul_mem' := by
    rintro a x ⟨L,hl,hL,hx⟩
    exact ⟨L,hl,hL,L.smul_mem a hx⟩

theorem stable_local (h : Function.Commute f.act g.act) : g.Stable f.localPart := by
  rintro x ⟨L,hl,hL,hx⟩
  obtain ⟨s,hs,rfl⟩ := Submodule.fg_def.mp hl
  let P := Submodule.span A (s ∪ g.act '' s)
  have le : Submodule.span A s ≤ g.inverse P :=
    Submodule.span_le.mpr fun y hy => ⟨Submodule.subset_span (Or.inl hy),Submodule.subset_span (Or.inr ⟨y,hy,rfl⟩)⟩
  refine ⟨P,Submodule.fg_span (hs.union (hs.image _)),?_,(le hx).2⟩
  apply f.stable_span
  rintro y (hy | ⟨z,hz,rfl⟩)
  · exact (le (hL y (Submodule.subset_span hy))).1
  · rw [h]
    exact (le (hL z (Submodule.subset_span hz))).2

variable [IsNoetherianRing A]

theorem local_of_bound {L : Submodule A M} (hl : L.FG) (x : M)
    (hx : ∀ k, f.act^[k] x ∈ L) : x ∈ f.localPart := by
  let s := range (fun k => f.act^[k] x)
  refine ⟨Submodule.span A s,hl.of_le (Submodule.span_le.mpr ?_),f.stable_span s ?_,
    Submodule.subset_span ⟨0,rfl⟩⟩
  · rintro _ ⟨k,rfl⟩
    exact hx k
  · rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨k+1,iterate_succ_apply' ..⟩

theorem fg_hull {L : Submodule A M} (hl : L.FG) (h : L ≤ f.localPart) : (f.hull L).FG := by
  obtain ⟨s,hs,rfl⟩ := Submodule.fg_def.mp hl
  have he (x : s) : ∃ P : Submodule A M, P.FG ∧ f.Stable P ∧ x.val ∈ P :=
    h (Submodule.subset_span x.prop)
  choose P hp hf hm using he
  have := hs.to_subtype
  apply (Submodule.fg_iSup P hp).of_le
  apply f.least
  · have e : iSup P ≤ f.inverse (iSup P) := iSup_le fun y z hz =>
      ⟨le_iSup P y hz,le_iSup P y (hf y z hz)⟩
    exact fun _ hx => (e hx).2
  · exact Submodule.span_le.mpr fun x hx => le_iSup P ⟨x,hx⟩ (hm ⟨x,hx⟩)
end Operator

end lFinite

/-!
## A common finite lattice for commuting operators
-/

section lAll

open scoped Classical
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [IsNoetherianRing A]
  {J : Type} [Fintype J] (f : J → Operator A M)
  (hc : ∀ i j, Function.Commute (f i).act (f j).act)

include hc in
theorem finite (L : Submodule A M) (hl : L.FG) (hf : ∀ j, L ≤ (f j).localPart) :
    ∃ P : Submodule A M, L ≤ P ∧ P.FG ∧ ∀ j, (f j).Stable P := by
  have he (s : Finset J) : ∃ P : Submodule A M, L ≤ P ∧ P.FG ∧
      (∀ j, P ≤ (f j).localPart) ∧ ∀ j ∈ s, (f j).Stable P := by
    induction s using Finset.induction_on with
    | empty => exact ⟨L,le_rfl,hl,hf,by simp⟩
    | insert i s _ ih =>
      obtain ⟨P,hp,hh,hb,hs⟩ := ih
      refine ⟨(f i).hull P,hp.trans ((f i).le_hull _),(f i).fg_hull hh (hb i),
        fun j => (f i).least _ ((f j).stable_local (f i) (hc j i)) (hb j),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (f j).stable _
      · exact (f i).preserve (f j) _ (hc i j) (hs j hj)
  obtain ⟨P,hp,hh,_,hs⟩ := he Finset.univ
  exact ⟨P,hp,hh,fun j => hs j (Finset.mem_univ j)⟩

end lAll

end
end SharpPeriods.ApparentLattice
