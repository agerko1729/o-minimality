module

public import PeriodMixedStalks.Affine
public import PeriodMixedStalks.Comparison

@[expose] public section

/-!
# Strictness for algebraic sections over any affine open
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

variable (X Y : Part M) (A B : Part N)

def tests (X Y : Part M) : Subspaces M :=
  fun x => (Map.fiber X.i x).range ⊓ (Map.fiber Y.i x).range

theorem allowed_iff (U : S.left.Opens) : allowed (tests X Y) U = piece X U ⊓ piece Y U := by
  ext a
  constructor
  · intro h
    exact ⟨(MixedComparison.sections_iff X a).mpr (fun x hx => (h x hx).1),
      (MixedComparison.sections_iff Y a).mpr (fun x hx => (h x hx).2)⟩
  rintro ⟨h,k⟩ x hx
  exact ⟨(MixedComparison.sections_iff X a).mp h x hx,(MixedComparison.sections_iff Y a).mp k x hx⟩

def OnAffine (f : M ⟶ N) (X Y : Part M) (A B : Part N) :=
  ∀ U : S.left.Opens, IsAffineOpen U →
    (piece X U ⊓ piece Y U).map (Map.app f U) = piece A U ⊓ piece B U ⊓ (Map.app f U).range

theorem Strict.affine (h : Strict f X Y A B) (a : Into f X A) (b : Into f Y B) : OnAffine f X Y A B := by
  intro U hU
  apply le_antisymm
  · rintro _ ⟨z,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨a _ hx,b _ hy⟩,z,rfl⟩
  intro v hv
  rw [← allowed_iff]
  refine affine_lift f _ hU v fun s hs => ?_
  obtain ⟨V,k,hk,he⟩ := (h.localSections v s hs).mpr
    ⟨⟨germ_range _ _ _ hv.1.1,germ_range _ _ _ hv.1.2⟩,germ_range _ _ _ hv.2⟩
  exact ⟨V,k,hk,(allowed_iff X Y V).symm ▸ he⟩

end SharpPeriods.MixedStalks
