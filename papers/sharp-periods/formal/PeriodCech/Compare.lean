module

public import PeriodCech.Eliminate
public import PeriodCech.Correction

@[expose] public section

/-!
# Surjectivity and the kernel of the relative Čech comparison
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m k : ℕ} {U : Cover X m} {A : Set X}
  {D : Diagram.System (shape m)} (T : U.Atlas A D)

theorem lift_cycle {c : Chain X k} (hc : c ∈ supports (U.small k)) (hv : IsCycle A k c) :
    ∃ z ∈ D.cycles k, T.project k z = c := by
  obtain ⟨x,hx,he⟩ := T.project_lift hc
  cases k with
  | zero => exact ⟨x,⟨hx,D.degree_zero hx⟩,he⟩
  | succ n =>
    change T.augment (n+1) (x (n+1)) = c at he
    have hr := T.augment_diff x n
    rw [he] at hr
    have ha := (supports (within A n)).add_mem hr hv
    rw [sub_add_cancel] at ha
    obtain ⟨y,hy,hd,hf⟩ := T.eliminate_all (D.complex T.cancel _ ⟨x,hx,rfl⟩) ha
    refine ⟨x-y,⟨(D.grade _).sub_mem hx hy,?_⟩,?_⟩
    · change D.diff (x-y) = 0
      rw [map_sub,hd,sub_self]
    change T.augment (n+1) ((x-y) (n+1)) = c
    rw [Pi.sub_apply,hf,sub_zero,he]

theorem lifts (v : H A k) : ∃ z ∈ D.cycles k, Represents A k (T.project k z) v := by
  obtain ⟨c,hc,hv⟩ := U.small_cycle v
  obtain ⟨z,hz,he⟩ := T.lift_cycle hc hv.isCycle
  exact ⟨z,hz,he.symm ▸ hv⟩

/-- The only total cycles whose projections vanish in ordinary
relative singular homology are total boundaries. -/
theorem kernel {z : D.Total} (hz : z ∈ D.cycles k) (hv : residue A k (T.project k z) = 0) :
    z ∈ D.boundaries k := by
  obtain ⟨b,hb,hr⟩ := U.small_filling (T.augment_small (z k)) hv
  obtain ⟨x,hx,he⟩ := T.project_lift hb
  change T.augment (k+1) (x (k+1)) = b at he
  have hd := T.augment_diff x k
  rw [he] at hd
  have ha : T.augment k ((z-D.diff x) k) ∈ supports (within A k) := by
    have hh := (supports (within A k)).sub_mem hr hd
    rw [Pi.sub_apply,map_sub]
    simpa only [sub_sub_sub_cancel_right] using hh
  have hu : D.diff x ∈ D.boundaries k := ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he,_⟩ := T.eliminate_all ((D.cycles k).sub_mem hz (D.complex T.cancel k hu)) ha
  exact ⟨y+x,(D.grade _).add_mem hy hx,by rw [map_add,he,sub_add_cancel]⟩

theorem kernel_iff {z : D.Total} (hz : z ∈ D.cycles k) :
    z ∈ D.boundaries k ↔ residue A k (T.project k z) = 0 := by
  refine ⟨?_,T.kernel hz⟩
  rintro ⟨x,_,rfl⟩
  exact T.augment_boundary x k

end Cover.Atlas
end SharpPeriods.Cech
