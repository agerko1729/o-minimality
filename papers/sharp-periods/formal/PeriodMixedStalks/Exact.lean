module

public import PeriodMixedStalks.Fiber

@[expose] public section

/-!
# Exactness of vector bundle maps at complex points
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeComparison HodgeBundles

variable {S : Schemes.Space} {M N L : S.left.Modules} (f : M ⟶ N) (g : N ⟶ L) (x : Schemes.Point S)

theorem composite (s : S.left) (v : Stalk.space M s) :
    Map.stalk (f ≫ g) s v = Map.stalk g s (Map.stalk f s v) := by
  obtain ⟨U,h,b,rfl⟩ := M.presheaf.exists_germ_eq v
  change Map.stalkMap (f ≫ g) s (Stalk.germ M s h b) =
    Map.stalkMap g s (Map.stalkMap f s (Stalk.germ M s h b))
  rw [Map.germ,Map.germ,Map.germ]
  rfl

theorem zero_stalk (s : S.left) (v : Stalk.space M s) :
    Map.stalk (0 : M ⟶ N) s v = 0 := by
  obtain ⟨U,h,b,rfl⟩ := M.presheaf.exists_germ_eq v
  change Map.stalkMap (0 : M ⟶ N) s (Stalk.germ M s h b) = _
  rw [Map.germ]
  exact map_zero _

variable [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  [SheafOfModules.IsLocallyFree L] [SheafOfModules.IsFiniteType L]

theorem exact_at (h : f ≫ g = 0) (he : Exact (Map.fiber f x) (Map.fiber g x)) :
    Exact (Map.stalk f (Schemes.origin x)) (Map.stalk g (Schemes.origin x)) := by
  let u := Map.stalk f (Schemes.origin x)
  let v := Map.stalk g (Schemes.origin x)
  have hc : u.range ≤ v.ker := by
    rintro _ ⟨a,rfl⟩
    change Map.stalk g _ (Map.stalk f _ a) = 0
    rw [← composite,h,zero_stalk]
  have hl : ∀ a, v a ∈ radical (ring x) (germs L x) →
      ∃ b ∈ u.range, a - b ∈ radical (ring x) (germs N x) := by
    intro a ha
    have hv := (zero L x _).mpr ha
    rw [natural] at hv
    obtain ⟨w,hw⟩ := (he _).mp hv
    obtain ⟨c,rfl⟩ := onto M x w
    refine ⟨u c,⟨c,rfl⟩,(zero N x _).mp ?_⟩
    rw [map_sub,natural,hw,sub_self]
  exact LinearMap.exact_iff.mpr (lift_exact v u.range hc hl).1.symm

end SharpPeriods.MixedStalks
