module

public import PeriodAdmissibleWeights.Opposite
public import PeriodAdmissibleWeights.Intersection

@[expose] public section

/-!
# High-degree injectivity over successive weight layers
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {N : Module.End R V} {X Y : Submodule R V} {c : ℤ} {P : ℤ → Submodule R V}
  (h : Layer N X Y c P)

namespace Layer

include h

variable {n : ℕ} (hn : N^n=0) (t : ∀ j, Test N X Y c P j)
include hn t

theorem high_injective (k : ℤ) (j : ℕ) (hk : c+j ≤ k+1) :
    Y ⊓ (step N Y c P (k-2*j)).comap (N^j) ≤ step N Y c P k := by
  rintro v ⟨hy,hv⟩
  let s := (k+1-c).toNat
  have hs : k=c+s-1 := by unfold s;omega
  have hr : j ≤ s := by omega
  have ha := power N Y c P _ (s-j) hv
  rw [← Module.End.mul_apply,← pow_add,Nat.sub_add_cancel hr,
    show k-2*(j:ℤ)-2*↑(s-j)=c-s-1 by omega] at ha
  have e := h.recover t s hy ((show step N Y c P _ ≤ _ from le_sup_right) ha)
  rw [← hs] at e
  obtain ⟨x,hx,w,hw,eq⟩ := Submodule.mem_sup.mp e
  have hj : (N^j) x ∈ P (k-2*j) := by
    rw [← h.intersection t hn]
    refine ⟨stable_power h.before j hx,?_⟩
    rw [eq_sub_of_add_eq eq,map_sub]
    exact (step _ _ _ _ _).sub_mem hv (power N Y c P k j hw)
  rw [← eq]
  exact (step _ _ _ _ _).add_mem (h.grow _ (h.reflect k j hk ⟨hx,hj⟩)) hw

/-- All required estimates propagate to the next extension. -/
theorem following {Z : Submodule R V} {d : ℤ} (hy : Y ≤ Z) (hz : MapsTo N Z Z) (hd : c ≤ d) :
    Layer N Y Z d (step N Y c P) where
  inclusion := hy
  before := h.after
  after := hz
  bound := h.into
  mono := h.steps
  move k := by simpa using power N Y c P k 1
  low := h.first hn
  high := ⟨_,h.top hn _ le_rfl⟩
  reflect k j ht := h.high_injective hn t k j (by omega)

end Layer

end SharpPeriods.AdmissibleWeights
