module

public import PeriodAdmissibleWeights.Layer

@[expose] public section

/-!
# Growth and degree shifts in a weight step
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {N : Module.End R V} {X Y : Submodule R V} {c : ℤ} {P : ℤ → Submodule R V}
  (h : Layer N X Y c P)

namespace Layer

include h

theorem old (k : ℤ) (j : ℕ) : MapsTo (N^j : Module.End R V) (P k) (P (k-2*j)) := by
  induction j with
  | zero => simpa using (show MapsTo (1 : Module.End R V) (P k) (P k) from fun _ hv => hv)
  | succ j ih =>
    rw [pow_succ',show k-2*↑(j+1)=k-2*j-2 by omega]
    exact fun _ hv => h.move _ (ih hv)

omit h in
theorem stable_power {Q : Submodule R V} (hq : MapsTo N Q Q) (j : ℕ) :
    MapsTo (N^j : Module.End R V) Q Q := by
  induction j with
  | zero => exact fun _ hv => hv
  | succ j ih =>
    rw [pow_succ']
    exact fun _ hv => hq (ih hv)

theorem contains (k : ℤ) : P k ≤ seed N Y c P k :=
  fun _ hv => ⟨h.inclusion (h.bound k hv),h.old k _ hv⟩

theorem seed_le (k : ℤ) : X ⊓ seed N Y c P k ≤ P k := by
  rintro v ⟨hx,_,hr⟩
  by_cases e : k < c
  · have f : length c k = 0 := by unfold length;omega
    simpa [f] using hr
  exact h.reflect k (length c k) (by unfold length;omega) ⟨hx,hr⟩

theorem old_term {k : ℤ} {j : ℕ} (hs : length c k ≤ j) {v : V}
    (hv : v ∈ seed N Y c P k) : (N^j) v ∈ P (k-2*j) := by
  have hw := h.old _ (j-length c k) hv.2
  rw [← Module.End.mul_apply,← pow_add,Nat.sub_add_cancel hs,
    show k-2*↑(length c k)-2*↑(j-length c k)=k-2*j by omega] at hw
  exact hw

theorem seeds : Monotone (seed N Y c P) := by
  intro k m hk v hv
  refine ⟨hv.1,h.mono (show k-2*↑(length c m) ≤ m-2*↑(length c m) by omega) ?_⟩
  exact h.old_term (by unfold length;omega) hv

theorem steps : Monotone (step N Y c P) :=
  fun _ _ hk => iSup_mono fun _ => Submodule.map_mono (h.seeds (add_le_add_left hk _))

theorem grow (k : ℤ) : P k ≤ step N Y c P k :=
  (h.contains k).trans (start N Y c P k)

theorem into (k : ℤ) : step N Y c P k ≤ Y :=
  iSup_le fun j => Submodule.map_le_iff_le_comap.mpr fun _ hv => stable_power h.after j hv.1

end Layer

end SharpPeriods.AdmissibleWeights
