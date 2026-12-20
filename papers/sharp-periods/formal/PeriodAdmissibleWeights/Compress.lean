module

public import PeriodAdmissibleWeights.Lift

@[expose] public section

/-!
# Reducing a relation between successive monodromy strings
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {N : Module.End R V} {X Y : Submodule R V} {c : ℤ} {P : ℤ → Submodule R V}
  (h : Layer N X Y c P)

namespace Layer

include h

variable (t : ∀ j, Test N X Y c P j)
include t

/-- Shift the representative of the second string so that the
combined starting vector is again a primitive lift. -/
theorem compress {m : ℤ} {j : ℕ} (hj : j < length c m) {x w : V}
    (hx : x ∈ seed N Y c P m) (hw : w ∈ Y) (hr : (N^j) (x + N w) ∈ X) :
    ∃ z ∈ step N Y c P (m+2), w-z ∈ X ∧ x+N z ∈ seed N Y c P m := by
  let s := length c m
  have hs : c+s=m+1 := by unfold s length; unfold length at hj;omega
  have hz : (N^s) (x + N w) ∈ X := by
    have v := stable_power h.before (s-j) hr
    rwa [← Module.End.mul_apply,← pow_add,Nat.sub_add_cancel hj.le] at v
  have hw' : (N^(s+1)) w ∈ X := by
    rw [map_add] at hz
    rw [pow_succ,Module.End.mul_apply]
    simpa only [add_sub_cancel_left] using X.sub_mem hz (show (N^s) x ∈ X from h.bound _ hx.2)
  obtain ⟨z,hz,he⟩ := h.lift t (s+1) hw hw'
  have hr' : length c (c+↑(s+1)-1) = s+1 := by unfold length;omega
  have ha : (N^s) (N z) ∈ P (m-2*s) := by
    have ha := h.old_term (j:=s+1) hr'.le hz
    rw [pow_succ,Module.End.mul_apply] at ha
    exact h.mono (by omega) ha
  refine ⟨z,start N Y c P _ (h.seeds (by omega) hz),he,?_⟩
  exact (seed N Y c P m).add_mem hx ⟨h.after hz.1,ha⟩

end Layer

end SharpPeriods.AdmissibleWeights
