module

public import PeriodRelativeBettiNerve.Deform
public import PeriodRelativeBettiNerve.Window
public import PeriodCycles.Criterion

@[expose] public section

/-!
# Relative chain filling inside a prescribed neighborhood
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set CategoryTheory Cycles Cycles.Transport Cycles.Chains unitInterval

variable {X : Type} [TopologicalSpace X] {A U W : Set X} {n : ℕ}

abbrev sub (A U : Set X) := (Subtype.val : U → X) ⁻¹' A

theorem into_iff (x : Chain U n) :
    mapping (incl U) n x ∈ supports (Cycles.Chains.within A n) ↔ x ∈ supports (Cycles.Chains.within (sub A U) n) := by
  let f : Simp U n → Simp X n := fun w => (incl U).comp w
  have hf : Function.Injective f := fun _ _ e => ContinuousMap.ext fun z =>
    Subtype.ext (ContinuousMap.congr_fun e z)
  refine ⟨fun h w hw => h (a := f w) ?_,supports_push (f := f) (T := within A n) (S := within (sub A U) n) (fun _ e => e)⟩
  apply Finsupp.mem_support_iff.mpr
  change Finsupp.mapDomain f x (f w) ≠ 0
  rw [Finsupp.mapDomain_apply_of_injective hf]
  exact Finsupp.mem_support_iff.mp hw

theorem into_cycle {c : Chain U n} (h : IsCycle A n (mapping (incl U) n c)) :
    IsCycle (sub A U) n c := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary X n _ ∈ _ at h
    rw [boundary_mapping] at h
    exact (into_iff _).mp h

namespace Deformation

variable (H : Deformation A U W)

def motion : C(I × U,↥W) := ⟨fun z => ⟨H.H z,H.within _ _⟩,H.H.continuous.subtype_mk _⟩

def arrow (t : I) : pair (sub A U) ⟶ pair (sub A W) :=
  ofMap ⟨fun z => H.motion (t,z),H.motion.continuous.comp (continuous_const.prodMk continuous_id)⟩ (H.relative t)

theorem zero (c : Chain U n) (hc : IsCycle (sub A U) n c) :
    residue (sub A W) n (mapping (underlying (H.arrow 0)) n c) = 0 := by
  obtain ⟨v,hv⟩ := hc.represents
  have e := relative_homotopy n H.motion H.relative (H.arrow 0) (H.arrow 1) (fun _ => rfl) (fun _ => rfl)
  have h₀ := hv.map (H.arrow 0)
  have h₁ := hv.map (H.arrow 1)
  rw [e] at h₀
  exact h₀.trans (h₁.symm.trans (residue_relative _ _ (mapping_within _ H.finish _)))

include H in
theorem fill {c : Chain X n} (hc : c ∈ supports (Cycles.Chains.within U n)) (hd : IsCycle A n c) :
    ∃ b ∈ supports (Cycles.Chains.within W (n+1)), c - boundary X n b ∈ supports (Cycles.Chains.within A n) := by
  obtain ⟨a,rfl⟩ := (mapping_range U n).ge hc
  obtain ⟨b,hb⟩ := (residue_eq_zero_iff _).mp (H.zero a (into_cycle hd))
  have he := (into_iff _).mpr hb
  have hm : (incl W).comp (underlying (H.arrow 0)) = incl U := ContinuousMap.ext H.start
  rw [map_sub,← mapping_comp,hm,← boundary_mapping] at he
  exact ⟨_,(mapping_range W _).le ⟨b,rfl⟩,he⟩

end Deformation

end SharpPeriods.Hyperdescent
