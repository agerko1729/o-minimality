module

public import PeriodKashiwaraGlue.Relative

@[expose] public section

/-!
# Reflection above the center of an original weight grade
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]


namespace Relative
variable {N : End R V} {W M : Flag R V} (h : Relative N W M)
include h

theorem map_lower (j : ℕ) {k i : ℤ} {v : V} (t : v∈W k ⊔ M i) :
    (N^j) v∈W k ⊔ M (i-2*j) := by
  obtain ⟨a,p,b,q,rfl⟩ := Submodule.mem_sup.mp t
  rw [map_add]
  exact Submodule.add_mem_sup (stable_power (h.stable k) j p) (move_power h.move j q)

theorem reflect (k : ℤ) (j : ℕ) (i : ℤ) (t : k+j ≤ i+1) {v : V} (u : v∈W k)
    (w : (N^j) v∈W (k-1) ⊔ M (i-2*j)) : v∈W (k-1) ⊔ M i := by
  let S := fun a => W (k-1) ⊔ M a
  have rising : Monotone S := fun _ _ b => sup_le_sup_left (h.relative.mono b) _
  by_contra! no
  have lower (a) (e : v∈S a) : i<a := by
    by_contra! d
    exact no (rising d e)
  obtain ⟨b,hb⟩ := h.relative.last
  obtain ⟨a,e,m⟩ := Int.exists_least_of_bdd (P := fun a => v∈S a)
    ⟨i,fun i' x => (lower i' x).le⟩ ⟨b,by simp [S,hb]⟩
  have ia := lower a e
  let r := (a-k).toNat
  have ar : a=k+r := by unfold r;omega
  have jr : j≤r := by omega
  have x := h.map_lower (r-j) w
  rw [power_add,Nat.sub_add_cancel jr] at x
  have y : (N^r) v∈S (k-r-1) := rising (by omega) x
  obtain ⟨z,hz,hv⟩ := represent (h.weights.mono (by omega : k-1≤k)) u e
  rw [ar] at hz
  have p : (N^r) z∈S (k-r-1) := by
    have f := stable_power (h.stable (k-1)) r hv
    rw [map_sub] at f
    simpa using (S (k-r-1)).sub_mem y (Submodule.mem_sup_left f)
  have q := h.injective k r z hz p
  rw [← ar] at q
  have s : v∈S (a-1) := by simpa using (S (a-1)).add_mem (Submodule.mem_sup_left hv) q
  have := m _ s
  omega
end Relative


end SharpPeriods.KashiwaraGlue
