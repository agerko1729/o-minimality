module

public import PeriodAdmissibleWeights.Growth

@[expose] public section

/-!
# Lifting nilpotent kernels without an invariant complement
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {N : Module.End R V} {X Y : Submodule R V} {c : ℤ} {P : ℤ → Submodule R V}
  (h : Layer N X Y c P)

namespace Layer

include h

theorem lift_iff (j : ℕ) : Test N X Y c P j ↔
    ∀ v ∈ Y, (N^j) v ∈ X → ∃ u ∈ seed N Y c P (c+j-1), v-u ∈ X := by
  have hj : length c (c+j-1) = j := by unfold length;omega
  rw [seed, hj, show c+(j:ℤ)-1-2*j=c-j-1 by omega]
  constructor
  · intro t v hv he
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,e⟩ := Submodule.mem_sup.mp (t ⟨he,v,hv,rfl⟩)
    refine ⟨v-b,⟨Y.sub_mem hv (h.inclusion hb),?_⟩,by simpa using hb⟩
    change (N^j) (v-b) ∈ P (c-j-1)
    rw [map_sub, ← e, add_sub_cancel_right]
    exact ha
  rintro t _ ⟨hx,v,hv,rfl⟩
  obtain ⟨u,hu,he⟩ := t v hv hx
  refine Submodule.mem_sup.mpr ⟨(N^j) u,hu.2,_,⟨v-u,he,rfl⟩,?_⟩
  rw [map_sub,add_sub_cancel]

theorem bounded {n : ℕ} (hn : N^n=0) (t : ∀ j, 0<j → j<n → Test N X Y c P j) :
    ∀ j, Test N X Y c P j := by
  intro j
  by_cases hj : j = 0
  · subst j
    exact (h.lift_iff 0).mpr fun _ _ hv => ⟨0,Submodule.zero_mem _,by simpa using hv⟩
  by_cases he : j<n
  · exact t j (by omega) he
  rintro _ ⟨_,v,_,rfl⟩
  rw [pow_eq_zero_of_le (by omega : n ≤ j) hn, LinearMap.zero_apply]
  exact Submodule.zero_mem _

variable (t : ∀ j, Test N X Y c P j)
include t

theorem lift (j : ℕ) {v : V} (hv : v ∈ Y) (he : (N^j) v ∈ X) :
    ∃ u ∈ seed N Y c P (c+j-1), v-u ∈ X :=
  (h.lift_iff j).mp (t j) v hv he

/-- If a term falls into the old weight, it has the correct
filtration degree there. -/
theorem return_term (k : ℤ) (j : ℕ) {v : V}
    (hv : v ∈ seed N Y c P k) (hj : (N^j) v ∈ X) :
    (N^j) v ∈ P (k-2*j) := by
  by_cases hs : length c k ≤ j
  · exact h.old_term hs hv
  have hk : c+j-1 ≤ k := by unfold length at hs;omega
  obtain ⟨u,hu,he⟩ := h.lift t j hv.1 hj
  have hd := h.seed_le k ⟨he,(seed N Y c P k).sub_mem hv (h.seeds hk hu)⟩
  have hm : (N^j) u ∈ P (k-2*j) :=
    h.mono (by omega) (h.old_term (j:=j) (by unfold length;omega) hu)
  simpa only [map_sub,sub_add_cancel] using (P _).add_mem (h.old k j hd) hm

end Layer

end SharpPeriods.AdmissibleWeights
