module

public import PeriodAdmissibleWeights.Tower
public import PeriodRelativeMonodromy

@[expose] public section

/-!
# The recursive subspaces are natural even before testing existence
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {S Z : Type} [CommRing S] [AddCommGroup Z] [Module S Z]
  {N : Module.End R V} {L : Module.End S Z} (f : V →+ Z) (e : ∀ v,L (f v) = f (N v))

include e

theorem map_step {Y : Submodule R V} {X : Submodule S Z} (c : ℤ)
    {P : ℤ → Submodule R V} {Q : ℤ → Submodule S Z} (h : MapsTo f Y X)
    (t : ∀ k,MapsTo f (P k) (Q k)) (k : ℤ) : MapsTo f (step N Y c P k) (step L X c Q k) := by
  apply RelativeMonodromy.maps_iSup
  rintro j _ ⟨u,hu,rfl⟩
  refine ⟨f u,⟨h hu.1,?_⟩,RelativeMonodromy.commute N L f e j u⟩
  change (L^_) (f u) ∈ Q _
  rw [RelativeMonodromy.commute N L f e]
  exact t _ hu.2

theorem natural {l : ℕ} {W : Fin (l+1) → Submodule R V} {U : Fin (l+1) → Submodule S Z}
    (c : Fin l → ℤ) (h : ∀ i, MapsTo f (W i) (U i)) (j : Fin (l+1)) (k : ℤ) :
    MapsTo f (tower N W c j k) (tower L U c j k) := by
  induction j using Fin.induction generalizing k with
  | zero =>
    rw [zero,zero]
    intro v hv
    change v = 0 at hv
    rw [hv,map_zero]
    exact Submodule.zero_mem _
  | succ i ih =>
    rw [succ,succ]
    exact map_step f e _ (h _) ih k

end SharpPeriods.AdmissibleWeights
