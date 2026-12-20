module

public import PeriodAdmissibleWeights.Tower
public import PeriodRelativeMonodromy

@[expose] public section

/-!
# Lifting from below the center through any number of levels
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open RelativeMonodromy (Relative upper lower)

variable {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
  {H : ℤ → Submodule R V} (e : Relative N W c H)

include e

theorem lift_below (h : Chain N W c) (i : Fin l) (r : ℕ) {k : ℤ} (hc : k+r ≤ c i)
    {v : V} (hv : v ∈ upper W H i k) :
    ∃ w ∈ upper W H i (k+2*r), v-(N^r) w ∈ W i.castSucc := by
  obtain ⟨a,ha⟩ := e.first
  generalize hd : (k-a).toNat = d
  induction d using Nat.strong_induction_on generalizing k v with
  | h d ih =>
    by_cases hk : k ≤ a
    · have hz : v = 0 := ha.le (e.monotone hk hv.2)
      exact ⟨0, Submodule.zero_mem _, by rw [hz,map_zero,sub_zero]; exact Submodule.zero_mem _⟩
    let s := (c i-k).toNat
    have hs : c i-s=k := by unfold s;omega
    have hr : r ≤ s := by omega
    obtain ⟨z,hz,he⟩ := e.surjective i s v (by rw [hs];exact hv)
    let b := (N^(s-r)) z
    have hb : b ∈ upper W H i (k+2*r) := by
      rw [show k+2*(r:ℤ)=c i+s-2*↑(s-r) by omega]
      exact e.top _ _ _ hz
    have hp : (N^r) b = (N^s) z := by
      rw [show b=(N^(s-r)) z from rfl,← Module.End.mul_apply,← pow_add,Nat.add_sub_of_le hr]
    rw [hs,← hp,← neg_sub,Submodule.neg_mem_iff] at he
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp he
    have hq : y ∈ upper W H i (k-1) := by
      refine ⟨?_,hy⟩
      rw [eq_sub_of_add_eq' he]
      exact (W _).sub_mem ((W _).sub_mem hv.1 (e.stable.power r _ hb.1)) (h.weights (Fin.castSucc_le_succ i) hx)
    obtain ⟨u,hu,hy⟩ := ih (k-1-a).toNat (by omega) (by omega : k-1+r ≤ c i) hq rfl
    refine ⟨b+u, (upper _ _ _ _).add_mem hb ⟨hu.1,e.monotone (by omega) hu.2⟩,?_⟩
    rw [map_add, sub_add_eq_sub_sub, ← he, add_sub_assoc]
    exact (W _).add_mem hx hy

end SharpPeriods.AdmissibleWeights
