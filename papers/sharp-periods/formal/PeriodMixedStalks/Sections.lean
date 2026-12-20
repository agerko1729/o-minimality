module

public import PeriodMixedStalks.Neighborhood

@[expose] public section

/-!
# Lifting fiberwise exactness to exactness on every stalk of the algebraic bundles
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} [Smooth S.hom] {M N L : S.left.Modules} (f : M ⟶ N) (g : N ⟶ L)
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  [SheafOfModules.IsLocallyFree L] [SheafOfModules.IsFiniteType L]

variable (h : f ≫ g = 0) (e : ∀ x : Schemes.Point S, Exact (Map.fiber f x) (Map.fiber g x))
include h e

theorem local_exact {U : S.left.Opens} (b : Γ(N,U)) (hb : Map.app g U b = 0) (s : S.left) (hs : s ∈ U) :
    ∃ (V : S.left.Opens) (k : V ≤ U) (_ : s ∈ V) (a : Γ(M,V)), Map.app f V a = Stalk.cut N k b := by
  obtain ⟨x,hx,hc⟩ := specializes s hs
  have hz : Map.stalk g _ (Stalk.germ N _ hx b) = 0 := (Map.germ _ _ _ _).trans (by rw [hb,map_zero])
  obtain ⟨v,hv⟩ := (exact_at f g x h (e x) _).mp hz
  obtain ⟨V,k,hy,a,ha,_⟩ := preimage _ hx f b v hv
  exact ⟨V,k,hc.mem_open V.isOpen hy,a,ha⟩

theorem exact_stalks (s : S.left) : Exact (Map.stalk f s) (Map.stalk g s) := by
  intro b
  constructor
  · obtain ⟨U,hu,a,rfl⟩ := N.presheaf.exists_germ_eq b
    intro ha
    have hu' : Stalk.germ L s hu (Map.app g U a) = 0 := (Map.germ g s hu a).symm.trans ha
    obtain ⟨V,k,hv,he⟩ := Stalk.null L s hu hu'
    obtain ⟨W,j,hw,c,hc⟩ := local_exact f g h e (Stalk.cut N k a) ((Map.cut g k a).symm.trans he) s hv
    refine ⟨Stalk.germ M s hw c,(Map.germ f s hw c).trans ?_⟩
    rw [hc,Stalk.germ_cut,Stalk.germ_cut]
  rintro ⟨a,rfl⟩
  rw [← composite,h,zero_stalk]

end SharpPeriods.MixedStalks
