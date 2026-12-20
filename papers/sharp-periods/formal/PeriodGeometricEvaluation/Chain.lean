module

public import PeriodGeometricEvaluation.Form

@[expose] public section

/-!
# Reading the relative form on a tame chain in the fiber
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

variable (z : Chain (Pt A) k) (hz : z ∈ supports (tame (AlgebraicBundleSheet.frame F).map k))

abbrev mapped := mapping (project S E x g eq) k z

include hz in
theorem mapped_tame :
    mapped S E x g eq z ∈ supports (tame ((layout S E).coords.place (S.store x) main) k) := by
  unfold mapped
  rw [← sum_atoms z,map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [map_smul,mapping_atom]
  exact Submodule.smul_mem _ _ (supported_atom (project_tame S E F x g eq ⟨σ,fun _ => mem_univ _,hz hσ⟩))

def Cycle {X : Type} [TopologicalSpace X] {n : ℕ} (v : Chain X n) : Prop := n = 0 ∨ Closed X n v

theorem mapped_closed (he : Cycle z) :
    Diagram.System.Description.ClosedNode (D := (layout S E).bundle.fiber (S.store x))
      k main (mapped S E x g eq z) := by
  cases k with
  | zero => trivial
  | succ k =>
    have h : boundary (Pt A) k z = 0 := he.resolve_left (Nat.succ_ne_zero _)
    change boundary _ k (mapping _ _ _) = 0
    rw [boundary_mapping,h,map_zero]

def moment (v : Omega ℂ A k) : Chain (Pt A) k →ₗ[ℂ] ℂ :=
  Chains.extend fun σ => if h : σ ∈ tame (AlgebraicBundleSheet.frame F).map k then
    AlgebraicBundleCompare.read F univ k v ⟨σ,fun _ => mem_univ _,h⟩ else 0

theorem moment_atom (v : Omega ℂ A k) (σ : AlgebraicBundleCompare.simplex F univ k) :
    moment F v (atom σ.val) = AlgebraicBundleCompare.read F univ k v σ := by
  rw [moment,extend_atom,dite_eq_left σ.prop.2]

include hz in
theorem read_chain (ω : Omega K R k) {w : Realization.Representatives (absolute K R).cochains}
    (hw : (absolute K R).cochains.Represents (concrete ω) w) :
    ((realization S E).forms w).ambient.cochain (S.store x) k main (mapped S E x g eq z) =
      moment F ((lift x g eq).pull k ω) z := by
  unfold mapped
  rw [← sum_atoms z,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  let ρ : AlgebraicBundleCompare.simplex F univ k := ⟨σ,fun _ => mem_univ _,hz hσ⟩
  rw [map_smul,map_smul,map_smul,mapping_atom]
  exact congrArg (_ • ·) ((read_form S E F x g eq ω hw ρ).trans (moment_atom F _ ρ).symm)

end SharpPeriods.GeometricEvaluation
