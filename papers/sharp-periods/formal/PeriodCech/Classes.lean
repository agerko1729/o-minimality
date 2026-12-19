module

public import PeriodCech.Compare

@[expose] public section

/-!
# Natural identification with ordinary relative singular homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m : ℕ} {U : Cover X m} {A : Set X}
  {D : Diagram.System (shape m)} (T : U.Atlas A D) (k : ℕ)

theorem maps_cycles : D.cycles k ≤ Chains.cycles A k (T.project k) := by
  intro z hz
  obtain ⟨v,hv⟩ := (T.augment_cycle hz).represents
  exact ⟨v,hv.symm⟩

/-- The map on cycles is complex-linear. This fixes the
linear structure independently of the quotient presentation. -/
def compareCycle : D.cycles k →ₗ[ℂ] H A k :=
  (classOf A k (T.project k)).comp (Submodule.inclusion (T.maps_cycles k))

theorem represents (x : D.cycles k) : Represents A k (T.project k x.val) (T.compareCycle k x) :=
  represents_class _ _ _ (Submodule.inclusion (T.maps_cycles k) x)

theorem surjective : Function.Surjective (T.compareCycle k) := by
  intro v
  obtain ⟨z,hz,he⟩ := T.lifts v
  exact ⟨⟨z,hz⟩,image_injective A k ((T.represents k _).symm.trans he)⟩

theorem ker : (T.compareCycle k).ker = (D.boundaries k).comap (D.cycles k).subtype := by
  ext x
  change T.compareCycle k x = 0 ↔ x.val ∈ D.boundaries k
  rw [T.kernel_iff x.2,show residue A k _ = _ from T.represents k x,← map_zero (Chains.image A k)]
  exact (image_injective A k).eq_iff.symm

/-- The kernel in the source quotient is exactly the submodule
of total boundaries, as computed in `ker`. -/
def linearEquiv :=
  @LinearMap.quotKerEquivOfSurjective ℂ (D.cycles k) (H A k) _ _ _ _ _ (T.compareCycle k) (T.surjective k)

theorem compare_eq (x y : D.cycles k) : T.compareCycle k x = T.compareCycle k y ↔ D.same k x y := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,T.ker]
  rfl

def compare : D.H k → H A k :=
  Quotient.lift (T.compareCycle k) (fun x y h => (T.compare_eq k x y).mpr h)

theorem bijective : Function.Bijective (T.compare k) := by
  constructor
  · intro x y h
    obtain ⟨v,rfl⟩ := D.project_surjective k x
    obtain ⟨w,rfl⟩ := D.project_surjective k y
    exact (D.class_eq k).mpr ((T.compare_eq k _ _).mp h)
  intro v
  obtain ⟨x,hx⟩ := T.surjective k v
  exact ⟨D.project k x,hx⟩

def equiv : D.H k ≃ H A k := Equiv.ofBijective (T.compare k) (T.bijective k)

@[simp] theorem equiv_project (x : D.cycles k) : T.equiv k (D.project k x) = T.compareCycle k x := rfl

end Cover.Atlas
end SharpPeriods.Cech
