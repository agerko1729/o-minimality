module

public import PeriodMixedStalks.Intersection

@[expose] public section

/-!
# A local linear splitting of a flat bundle morphism onto its image
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles
variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Module.Free R W] (u : V →ₗ[R] W)

theorem inverse_image (T : Test u.range) : ∃ t : W →ₗ[R] V, ∀ v, u (t (u v)) = u v := by
  let r := (LinearMap.id-T.p).codRestrict u.range T.diff
  have hr : r.comp u.range.subtype = LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    exact sub_eq_self.mpr (T.kill v.property)
  let _ := Module.Projective.of_split u.range.subtype r hr
  have he : u.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  obtain ⟨s,hs⟩ := u.rangeRestrict.exists_rightInverse_of_surjective he
  refine ⟨s.comp r,fun v => ?_⟩
  have e : r (u v) = u.rangeRestrict v := LinearMap.congr_fun hr (u.rangeRestrict v)
  change u (s (r (u v))) = _
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (u.rangeRestrict v))

variable {S : Schemes.Space} [Smooth S.hom] {M N : S.left.Modules}
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  {F : Connection M} {G : Connection N} {f : M ⟶ N}

theorem inverse_stalk (hf : RationalMorphism.Flat G F f) (x : Schemes.Point S) :
    ∃ t : germs N x →ₗ[ring x] germs M x, ∀ v,
      Map.stalk f (Schemes.origin x) (t (Map.stalk f (Schemes.origin x) v)) = Map.stalk f (Schemes.origin x) v :=
  inverse_image _ (split_image f x hf).some

end SharpPeriods.MixedStalks
