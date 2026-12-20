module

public import PeriodAdmissibleWeights.Lift
public import PeriodAdmissibleWeights.Bounds

@[expose] public section

/-!
# The two opposite-grade maps on the new weight quotient
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {N : Module.End R V} {X Y : Submodule R V} {c : ℤ} {P : ℤ → Submodule R V}
  (h : Layer N X Y c P)

namespace Layer

include h

theorem onto (k : ℤ) (r : ℕ) (hk : k+r ≤ c) :
    step N Y c P k ≤ X ⊔ (step N Y c P (k+2*r)).map (N^r) := by
  refine iSup_le fun j => ?_
  by_cases hj : j < r
  · rintro _ ⟨v,hv,rfl⟩
    apply (show X ≤ _ from le_sup_left)
    exact h.bound _ (h.old_term (j:=j) (by unfold length; omega) hv)
  have he := shift N Y c P (k+2*r) (j-r) r
  rw [add_sub_cancel_right,Nat.add_sub_of_le (by omega : r ≤ j)] at he
  rw [← he]
  exact (Submodule.map_mono (le_iSup (term N Y c P _) _)).trans le_sup_right

/-- Surjectivity modulo the lower weight at all degrees below
the symmetry center. -/
theorem preimage (k : ℤ) (r : ℕ) (hk : k+r ≤ c) {v : V}
    (hv : v ∈ X ⊔ step N Y c P k) :
    ∃ w ∈ step N Y c P (k+2*r), v - (N^r) w ∈ X := by
  have hm := (sup_le le_sup_left (h.onto k r hk)) hv
  obtain ⟨x,hx,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hm
  exact ⟨w,hw,by simpa using hx⟩

variable (t : ∀ j, Test N X Y c P j)
include t

/-- Injectivity modulo the preceding weight and level of the filtration. -/
theorem recover (r : ℕ) {v : V} (hv : v ∈ Y) (he : (N^r) v ∈ X ⊔ step N Y c P (c-r-1)) :
    v ∈ X ⊔ step N Y c P (c+r-1) := by
  obtain ⟨w,hw,hr⟩ := h.preimage (c-r-1) r (by omega) he
  rw [show c-(r:ℤ)-1+2*r=c+r-1 by omega] at hw
  rw [← map_sub] at hr
  obtain ⟨u,hu,hv'⟩ := h.lift t r (Y.sub_mem hv (h.into _ hw)) hr
  refine Submodule.mem_sup.mpr ⟨_,hv',u+w,(step N Y c P _).add_mem (start _ _ _ _ _ hu) hw,?_⟩
  rw [← add_assoc, sub_add_cancel, sub_add_cancel]

end Layer

end SharpPeriods.AdmissibleWeights
