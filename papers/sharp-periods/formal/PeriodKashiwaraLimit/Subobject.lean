module

public import PeriodKashiwaraLimit.Assembly

@[expose] public section

/-!
# Strictness of an opposed filtration in every subquotient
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

theorem restrict_step (s : Bool) (p k : ℤ) {x : V} (hx : x∈restrict M L k)
    (hy : x∈X.flag s p ⊔ restrict M U (k-1)) :
    ∃ u∈X.flag s p ⊓ restrict M L k,x-u∈restrict M L (k-1) := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp ((A k).spans s p hx)
  obtain ⟨u,hu,y,hz,rfl⟩ := Submodule.mem_sup.mp hv
  let H := X.flag s p ⊔ restrict M U (k-1)
  have j : y∈H := by
    have t : w∈H := Submodule.mem_sup_right ⟨e hw.1,hw.2⟩
    rw [← add_sub_cancel_left u y,← add_sub_cancel_right (u+y) w]
    exact H.sub_mem (H.sub_mem hy t) (Submodule.mem_sup_left hu.1)
  have d := separate s p (B k) ⟨hz.1,e hz.2.1,hz.2.2⟩ j (inf_le_inf_left _ (a (by omega)))
  refine ⟨u,hu,?_⟩
  rw [show u+y+w-u=y+w by abel]
  exact (restrict M L _).add_mem ⟨hz.2.1,d.2⟩ hw

theorem restrict_all (s : Bool) (p k n : ℤ) {x : V} (hx : x∈restrict M L n)
    (hy : x∈X.flag s p ⊔ restrict M U k) : x∈X.flag s p ⊔ restrict M L k := by
  by_cases v : k≤n
  swap
  · exact Submodule.mem_sup_right ⟨hx.1,a (le_of_not_ge v) hx.2⟩
  induction n,v using Int.leInduction generalizing x with
  | base => exact Submodule.mem_sup_right hx
  | succ n hn ih =>
    have b : restrict M U k ≤ restrict M U (n+1-1) := inf_le_inf_left _ (a (by omega))
    obtain ⟨u,hu,t⟩ := restrict_step a e A B s p (n+1) hx (sup_le_sup_left b (X.flag s p) hy)
    rw [add_sub_cancel_right] at t
    have g := ih t (Submodule.sub_mem _ hy (Submodule.mem_sup_left hu.1))
    rw [← sub_add_cancel x u]
    exact Submodule.add_mem _ g (Submodule.mem_sup_left hu.1)

theorem restrict_lifts (endM : ∃ n,M n=⊤) (k : ℤ) : Lifts X M L U k := by
  intro s p x hx
  obtain ⟨b,hb,y,hy,h⟩ := Submodule.mem_sup.mp hx.1
  obtain ⟨v,hv,z,hz,q⟩ := Submodule.mem_sup.mp hx.2
  obtain ⟨n,hn⟩ := endM
  have i : y-z∈restrict M L n := by
    rw [restrict,hn,inf_top_eq]
    rw [← eq_sub_iff_add_eq'] at h q
    rw [h,q,show x-b-(x-v)=v-b by abel]
    exact L.sub_mem hv hb
  obtain ⟨f,hf,d,hd,t⟩ := Submodule.mem_sup.mp (restrict_all a e A B s p k _ i
    (Submodule.sub_mem _ (Submodule.mem_sup_left hy.2) (Submodule.mem_sup_right hz)))
  have j : z+d=y-f := by rw [← eq_sub_iff_add_eq'] at t;rw [t];abel
  refine ⟨z+d,⟨by rw [j];exact (X.flag s p).sub_mem hy.2 hf,
    U.add_mem hz.1 (e hd.1),(M k).add_mem hz.2 hd.2⟩,?_⟩
  rw [← q,show v+z-(z+d)=v-d by abel]
  exact L.sub_mem hv hd.1


end SharpPeriods.KashiwaraLimit
