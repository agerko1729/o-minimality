module

public import PeriodGeometricEvaluation.Chain

@[expose] public section

/-!
# Every absolute fiber class has a tame ordinary representative
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricEvaluation

open AlgSphere.Single AlgebraicBundleSheet DeRham Hartshorne
open Cycles Cycles.Chains
open scoped Schemes AffineRings

variable {K R A : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R] [CommRing A] [Algebra ℂ A]
  (S : Emb K) (E : Emb R) (F : Emb A) (x : Pt K)
  (g : R →ₐ[ℂ] A) (eq : ∀ b, g (algebraMap K R b) = algebraMap ℂ A (x b))
  {k : ℕ}

theorem cycle_iff {X : Type} [TopologicalSpace X] {n : ℕ} (z : Chain X n) :
    Cycle z ↔ IsCycle ∅ n z := by
  rw [Cochains.cycle_iff]
  cases n with
  | zero => exact iff_of_true (.inl rfl) rfl
  | succ n => exact ⟨fun h => h.resolve_left (Nat.succ_ne_zero n),Or.inr⟩

theorem tame_rep (v : H (∅ : Set (Pt A)) k) :
    ∃ z, z ∈ supports (tame (AlgebraicBundleSheet.frame F).map k) ∧ Cycle z ∧ Represents ∅ k z v := by
  obtain ⟨c,hc⟩ := representative ∅ k v
  have h := (AlgebraicBundleSheet.full F).captures.same
  obtain ⟨z,hz,t,_,he⟩ := h.onto k c (fun _ _ _ => mem_univ _) ((Cochains.cycle_iff c).mp hc.isCycle)
  have hr : Represents ∅ k z v := by
    change residue _ _ c = _ at hc
    rw [he,map_add,residue_boundary,add_zero] at hc
    exact hc
  exact ⟨z,fun _ hs => (hz hs).2,(cycle_iff z).mpr hr.isCycle,hr⟩

end SharpPeriods.GeometricEvaluation
