module

public import PeriodMixedStalks.Intersection

@[expose] public section

/-!
# Lifting single and joint Betti flags to germs of algebraic sections
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeComparison HodgeBundles GeometricPeriods
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (x : Schemes.Point S)
  (X Y : Part D.M)

abbrev read := (D.identify.toDR x).symm.toLinearMap.comp (value D.M x)
abbrev atPoint := step (Schemes.origin x) X
abbrev fiber := X.space D.identify x

theorem read_germ {U : S.left.Opens} (h : Schemes.origin x ∈ U) (s : Γ(D.M,U)) :
    read D x (Stalk.germ D.M _ h s) = D.identify.sectionClass s x :=
  congrArg (D.identify.toDR x).symm (germ _ _ h s)

theorem read_equal (u v : germs D.M x) :
    read D x u = read D x v ↔ u - v ∈ radical (ring x) (germs D.M x) := by
  rw [← zero,map_sub,sub_eq_zero]
  exact (D.identify.toDR x).symm.injective.eq_iff

theorem read_step {v : germs D.M x} (h : v ∈ atPoint D x X) : read D x v ∈ fiber D x X := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨value X.N x w,rfl⟩

theorem pull_step (v : MixedComparison.V P x) (h : v ∈ fiber D x X) :
    ∃ w ∈ atPoint D x X, read D x w = v := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,rfl⟩ := onto X.N x z
  exact ⟨Map.stalk X.i _ w,⟨w,rfl⟩,hz⟩

def Lifts : Prop := ∀ v ∈ fiber D x X ⊓ fiber D x Y,
  ∃ w ∈ atPoint D x X ⊓ atPoint D x Y, read D x w = v

theorem single : Lifts D x X X := by
  rw [Lifts,inf_idem,inf_idem]
  exact pull_step D x X

theorem into_step {U : S.left.Opens} (h : Schemes.origin x ∈ U) (v : Γ(D.M,U))
    (hv : v ∈ (Map.app X.i U).range) : Stalk.germ D.M _ h v ∈ atPoint D x X := by
  obtain ⟨w,rfl⟩ := hv
  exact ⟨_,Map.germ X.i _ h w⟩

theorem joint (h : MixedStrictness.Joint D Y X x) : Lifts D x X Y := by
  intro v hv
  obtain ⟨U,hx,s,hs,e⟩ := h v ⟨hv.2,hv.1⟩
  exact ⟨Stalk.germ D.M _ hx s,⟨into_step D x X hx s hs.2,into_step D x Y hx s hs.1⟩,
    (read_germ D x hx s).trans e⟩

end SharpPeriods.MixedStalks
