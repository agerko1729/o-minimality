module

public import PeriodAdmissibleWeights.Injective
public import PeriodAdmissibleWeights.Surjective

@[expose] public section

/-!
# The primitive lifts are forced by any relative filtration
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open RelativeMonodromy (Relative upper lower)

variable {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
  {H : ℤ → Submodule R V} (e : Relative N W c H)

include e

/-- A genuine relative filtration supplies the required lifts. -/
theorem necessary (h : Chain N W c) (i : Fin l) (j : ℕ) :
    Test N (W i.castSucc) (W i.succ) (c i) (fun k => W i.castSucc ⊓ H k) j := by
  rintro _ ⟨ha,v,hv,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (killed e h i j hv ha)
  rw [map_add] at ha ⊢
  refine Submodule.mem_sup.mpr ⟨_,⟨?_,?_⟩,_,⟨x,hx,rfl⟩,add_comm _ _⟩
  · change (N^j) y ∈ W i.castSucc
    simpa only [add_sub_cancel_left] using (W _).sub_mem ha (e.stable.power j _ hx)
  rw [show c i-(j:ℤ)-1=c i+j-1-2*j by omega]
  exact e.power _ _ hy

theorem seed_inside (h : Chain N W c) (i : Fin l) (k : ℤ) :
    seed N (W i.succ) (c i) (fun a => W i.castSucc ⊓ H a) k ≤ upper W H i k := by
  intro v hv
  refine ⟨hv.1,?_⟩
  by_cases hc : k < c i
  · have hh : length (c i) k = 0 := by unfold length;omega
    simpa [hh] using hv.2.2
  exact reflect e h i k _ (by unfold length;omega) hv.1 hv.2.2

/-- For a known relative filtration, remove one image of the
nilpotent operator. The remainder is a primitive lift. -/
theorem subtract (h : Chain N W c) (i : Fin l) (k : ℤ) {v : V} (hv : v ∈ upper W H i k) :
    ∃ w ∈ upper W H i (k+2), v-N w ∈ seed N (W i.succ) (c i) (fun a => W i.castSucc ⊓ H a) k := by
  let r := length (c i) k
  have hr : k-2*r+↑(r+1) ≤ c i := by unfold r length;omega
  obtain ⟨w,hw,hx⟩ := lift_below e h i (r+1) hr (e.top i k r hv)
  rw [show k-2*(r:ℤ)+2*↑(r+1)=k+2 by omega] at hw
  have hw' : N w ∈ upper W H i k := by simpa using e.top i (k+2) 1 hw
  have ha := (upper W H i k).sub_mem hv hw'
  refine ⟨w,hw,ha.1,?_,e.power _ _ ha.2⟩
  change (N^r) (v-N w) ∈ W i.castSucc
  rwa [pow_succ, Module.End.mul_apply, ← map_sub] at hx


end SharpPeriods.AdmissibleWeights
