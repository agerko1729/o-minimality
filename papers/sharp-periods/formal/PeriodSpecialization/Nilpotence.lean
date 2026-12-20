module

public import PeriodSpecialization.Coherence
public import PeriodNearby.Filtration

@[expose] public section

/-!
# Uniform nilpotence on a finite interval
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function

set_option autoImplicit false

noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {P U : Submodule R M}
  {D : M →+ M}

/-- The scalar error disappears on the graded quotient. -/
def ScalarMod (D : M →+ M) (P U : Submodule R M) : Prop :=
  ∀ (a : R) x, x ∈ P → D (a • x) - a • D x ∈ U

variable (hP : Set.MapsTo D P P) (hU : Set.MapsTo D U U) (hc : ScalarMod D P U)

include hP hU hc in
theorem iterate_mod (j : ℕ) (a : R) {x : M} (hx : x ∈ P) :
    D^[j] (a • x) - a • D^[j] x ∈ U := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have he := U.add_mem (hU ih) (hc a _ (hP.iterate j hx))
    rwa [map_sub,sub_add_sub_cancel] at he

include hP hU hc in
theorem uniform_nilpotence (hf : P.FG)
    (hn : ∀ x ∈ P, ∃ k : ℕ, D^[k] x ∈ U) : ∃ k : ℕ, Set.MapsTo D^[k] P U := by
  obtain ⟨r,v,hv⟩ := fg_iff_exists_fin_generating_family.mp hf
  choose k hk using fun i => hn (v i) (hv ▸ subset_span (Set.mem_range_self i))
  let a := Finset.univ.sup k
  refine ⟨a,?_⟩
  rw [← hv]
  intro x hx
  change D^[a] x ∈ U
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    have hk' : k i ≤ a := Finset.le_sup (f := k) (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel hk',iterate_add_apply]
    exact hU.iterate _ (hk i)
  | zero => simp
  | add _ _ _ _ h h' => rw [iterate_map_add]; exact U.add_mem h h'
  | smul c x hx h =>
    have he := U.add_mem (iterate_mod hP hU hc a c (hv ▸ hx)) (U.smul_mem c h)
    rwa [sub_add_cancel] at he

variable {E : EulerOp R M}

theorem step_stable (hs : E.Stable P) (a : ℚ) : Set.MapsTo (E.step a) P P :=
  fun _ hx => P.sub_mem (hs hx) (P.smul_mem _ hx)

/-- This holds for an Euler operator t∇∂ when ∂ acts on the local ring. -/
def Residual (E : EulerOp R M) : Prop :=
  ∀ (c : R) x, ∃ b : R, E.op (c • x) - c • E.op x = b • E.t • x

theorem Residual.scalar_mod (h : Residual E) (a : ℚ) (hl : lower P E.t ≤ U) :
    ScalarMod (E.step a) P U := by
  intro c x hx
  obtain ⟨b,hb⟩ := h c x
  rw [EulerOp.apply_step,EulerOp.apply_step,smul_sub,smul_comm (E.constants a) c,
    sub_sub_sub_cancel_right,hb]
  exact U.smul_mem _ (hl (lower_mem _ _ hx))

end
end SharpPeriods.Specialization
