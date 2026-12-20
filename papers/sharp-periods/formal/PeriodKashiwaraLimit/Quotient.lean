module

public import PeriodKashiwaraLimit.Subobject

@[expose] public section

/-!
# Opposition in all subquotients of the original weight filtration
-/

noncomputable section

namespace SharpPeriods.KashiwaraLimit

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]


variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
variable {L U : Submodule ℂ V} {c : ℤ}
variable (a : Monotone M) (e : L≤U)
  (A : ∀ k,Opposed X (restrict M L) k) (B : ∀ k,Opposed X (restrict M U) k)
include a e A B

omit a e A in
theorem grade_spans (s : Bool) (p k : ℤ) :
    grade M L U k ≤ ((flags X L U).flag s p ⊓ grade M L U k) ⊔
      ((flags X L U).flag (!s) (k+1-p) ⊓ grade M L U k) ⊔ grade M L U (k-1) := by
  have v (s p) : X.flag s p ⊓ restrict M U k ≤ (flags X L U).flag s p ⊓ grade M L U k :=
    fun _ hx => ⟨Submodule.mem_sup_right ⟨hx.2.1,hx.1⟩,Submodule.mem_sup_right hx.2⟩
  exact sup_le (le_sup_left.trans le_sup_right)
    (((B k).spans s p).trans (sup_le_sup (sup_le_sup (v _ _) (v _ _)) le_sup_right))

theorem grade_disjoint (s : Bool) (p k : ℤ) {x y : V}
    (hx : x∈X.flag s p ⊓ restrict M U k) (hy : y∈X.flag (!s) (k+1-p) ⊓ restrict M U k)
    (t : x+y∈grade M L U (k-1)) : x∈grade M L U (k-1) := by
  obtain ⟨v,hv₀,r,hr,j⟩ := Submodule.mem_sup.mp t
  have m : v∈M k := by
    rw [← add_sub_cancel_right v r,j]
    exact (M k).sub_mem ((M k).add_mem hx.2.2 hy.2.2) (a (by omega) hr.2)
  obtain ⟨z,hz,u,hu,rfl⟩ := Submodule.mem_sup.mp ((A k).spans s p ⟨hv₀,m⟩)
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  have b := (B k).disjoint s p (x-v) (Submodule.sub_mem _ hx ⟨hv.1,e hv.2.1,hv.2.2⟩)
      (y-w) (Submodule.sub_mem _ hy ⟨hw.1,e hw.2.1,hw.2.2⟩) (by
        rw [show x-v+(y-w)=x+y-(v+w) by abel,← j,add_assoc (v+w) u r,add_sub_cancel_left]
        exact (restrict M U _).add_mem ⟨e hu.1,hu.2⟩ hr)
  rw [← add_sub_cancel v x]
  exact Submodule.add_mem_sup hv.2.1 b

theorem graded (endM : ∃ n,M n=⊤) (k : ℤ) : Opposed (flags X L U) (grade M L U) k := by
  refine ⟨fun s p => grade_spans B s p k,fun s p x hx y hy t => ?_⟩
  obtain ⟨v,hv,c⟩ := restrict_lifts a e A B endM k s p _ hx
  obtain ⟨w,hw,d⟩ := restrict_lifts a e A B endM k (!s) (k+1-p) _ hy
  let R := grade M L U (k-1)
  have f : v+w∈R := by
    rw [show v+w=x+y-((x-v)+(y-w)) by abel]
    exact R.sub_mem t (Submodule.mem_sup_left (L.add_mem c d))
  have i := grade_disjoint a e A B s p k hv hw f
  rw [← sub_add_cancel x v]
  exact R.add_mem (Submodule.mem_sup_left c) i


end SharpPeriods.KashiwaraLimit
