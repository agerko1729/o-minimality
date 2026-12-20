module

public import PeriodAdmissibleWeights.Tower
public import PeriodRelativeMonodromy

@[expose] public section

/-!
# The kernel bounds forced by the Lefschetz isomorphisms
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open RelativeMonodromy (Relative upper lower)

variable {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
  {H : ℤ → Submodule R V} (e : Relative N W c H)

include e

/-- High-degree injectivity through all the weights preceding the new one. -/
theorem reflect (h : Chain N W c) (i : Fin l) (k : ℤ) (j : ℕ) (hj : c i+j ≤ k+1)
    {v : V} (hv : v ∈ W i.succ) (he : (N^j) v ∈ H (k-2*j)) : v ∈ H k := by
  have drop (a : ℕ) (ha : v ∈ H (k+a)) : v ∈ H k := by
    induction a with
    | zero => simpa using ha
    | succ a ih =>
      have ht : k+↑(a+1)-1=k+a := by omega
      apply ih
      rw [← ht]
      refine e.reflect h.first _ j i.succ ?_ hv ha (e.monotone (by omega) he)
      intro b hb
      have hd := h.centers (Fin.succ_le_succ_iff.mp hb)
      omega
  obtain ⟨b,hb⟩ := e.last
  exact drop (b-k).toNat (e.monotone (by omega : b ≤ _) (by rw [hb]; exact Submodule.mem_top))

theorem induced (h : Chain N W c) (i : Fin l) :
    Layer N (W i.castSucc) (W i.succ) (c i) (fun k => W i.castSucc ⊓ H k) where
  inclusion := h.weights (Fin.castSucc_le_succ i)
  before := h.stable _
  after := h.stable _
  bound _ := inf_le_left
  mono _ _ ht := inf_le_inf le_rfl (e.monotone ht)
  move _ _ hv := ⟨h.stable _ hv.1,e.move _ hv.2⟩
  low := by obtain ⟨a,ha⟩ := e.first;exact ⟨a,by rw [ha,inf_bot_eq]⟩
  high := by obtain ⟨b,hb⟩ := e.last;exact ⟨b,by rw [hb,inf_top_eq]⟩
  reflect k j hj _ hv := ⟨hv.1,reflect e h i k j hj (h.weights (Fin.castSucc_le_succ i) hv.1) hv.2.2⟩

/-- A vector killed modulo the preceding weight has a representative
of degree at most the center plus the length minus one. -/
theorem killed (h : Chain N W c) (i : Fin l) (r : ℕ) {v : V}
    (hv : v ∈ W i.succ) (he : (N^r) v ∈ W i.castSucc) : v ∈ W i.castSucc ⊔ H (c i+r-1) := by
  have drop (a : ℕ) (ha : v ∈ W i.castSucc ⊔ H (c i+r-1+a)) :
      v ∈ W i.castSucc ⊔ H (c i+r-1) := by
    induction a with
    | zero => simpa using ha
    | succ a ih =>
      apply ih
      rw [show c i+r-1+↑(a+1)=c i+↑(a+r) by omega] at ha
      obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp ha
      have ey : y = v-x := eq_sub_of_add_eq' eq
      have ht : y ∈ W i.succ := ey.symm ▸ (W _).sub_mem hv (h.weights (Fin.castSucc_le_succ i) hx)
      have hp : (N^(a+r)) y ∈ W i.castSucc := by
        rw [ey,pow_add,Module.End.mul_apply,map_sub]
        exact e.stable.power a _ ((W _).sub_mem he (e.stable.power r _ hx))
      have hh := e.injective i (a+r) y ⟨ht,hy⟩ ((show W _ ≤ _ from le_sup_left) hp)
      rw [lower,show c i+↑(a+r)-1=c i+r-1+a by omega] at hh
      rw [← eq]
      exact (W i.castSucc ⊔ _).add_mem ((show W _ ≤ _ from le_sup_left) hx) hh
  obtain ⟨b,hb⟩ := e.last
  apply drop (b-c i-r+1).toNat
  apply (show H _ ≤ _ from le_sup_right)
  exact e.monotone (by omega : b ≤ _) (by rw [hb];exact Submodule.mem_top)

end SharpPeriods.AdmissibleWeights
