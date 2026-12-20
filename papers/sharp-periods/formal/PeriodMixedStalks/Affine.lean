module

public import PeriodMixedStalks.Constraints
public import PeriodMixedStalks.Sections

@[expose] public section

/-!
# Lifting algebraic sections on the entire affine open
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles HodgeComparison AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} {U V : S.left.Opens}

variable (f : M ⟶ N) [Smooth S.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

theorem affine_lift (K : Subspaces M) (hU : IsAffineOpen U) (v : Γ(N,U))
    (h : ∀ s ∈ U, ∃ (V : S.left.Opens) (k : V ≤ U), s ∈ V ∧
      Stalk.cut N k v ∈ (allowed K V).map (Map.app f V)) :
    v ∈ (allowed K U).map (Map.app f U) := by
  refine cleared hU _ v fun s hs => ?_
  obtain ⟨V,k,hv,z,hz,eq⟩ := h s hs
  obtain ⟨a,j,ha⟩ := hU.exists_basicOpen_le ⟨s,hv⟩ hs
  obtain ⟨n,hn⟩ := clear_lift K f a hU v ⟨_,allowed_cut K j hz,
    (Map.cut _ _ _).symm.trans ((congrArg _ eq).trans (cut_cut _ _ _ _))⟩
  exact ⟨a,n,ha,hn⟩

variable {L : S.left.Modules} (g : N ⟶ L) [SheafOfModules.IsLocallyFree L] [SheafOfModules.IsFiniteType L]

theorem exact_affine (h : f ≫ g = 0) (e : ∀ x : Schemes.Point S, Exact (Map.fiber f x) (Map.fiber g x))
    (hU : IsAffineOpen U) : Exact (Map.app f U) (Map.app g U) := by
  intro v
  constructor
  · intro hv
    obtain ⟨w,_,hw⟩ := affine_lift f (fun _ => ⊤) hU v fun s hs => by
      obtain ⟨W,k,hk,a,ha⟩ := local_exact f g h e v hv s hs
      exact ⟨W,k,hk,a,fun _ _ => Submodule.mem_top,ha⟩
    exact ⟨w,hw⟩
  rintro ⟨a,rfl⟩
  change Map.app (f ≫ g) U a = 0
  rw [h]
  rfl

end SharpPeriods.MixedStalks
