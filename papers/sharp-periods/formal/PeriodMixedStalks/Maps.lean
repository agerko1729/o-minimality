module

public import PeriodMixedStalks.Betti

@[expose] public section

/-!
# The image of a filtered morphism at a scheme point
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles GeometricPeriods
variable {S : Schemes.Space} {M N : S.left.Modules} (f : M ⟶ N) (X Y : Part M) (A B : Part N)
  (s : S.left)

def Into (X : Part M) (A : Part N) : Prop :=
  ∀ U, MapsTo (Map.app f U) (Map.app X.i U).range (Map.app A.i U).range

theorem into_stalk (h : Into f X A) : MapsTo (Map.stalk f s) (step s X) (step s A) := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨U,hu,w,rfl⟩ := X.N.presheaf.exists_germ_eq a
  obtain ⟨b,hb⟩ := h U (show Map.app X.i U w ∈ (Map.app X.i U).range from ⟨w,rfl⟩)
  refine ⟨Stalk.germ A.N _ hu b,?_⟩
  change Map.stalkMap A.i s (Stalk.germ _ _ hu b) =
    Map.stalkMap f s (Map.stalkMap X.i s (Stalk.germ _ _ hu w))
  rw [Map.germ,Map.germ,Map.germ,hb]

abbrev partImage := (step s X ⊓ step s Y).map (Map.stalk f s)
def StrictAt := partImage f X Y s = step s A ⊓ step s B ⊓ image f s

theorem included (ha : Into f X A) (hb : Into f Y B) :
    partImage f X Y s ≤ step s A ⊓ step s B ⊓ image f s := by
  rintro _ ⟨a,⟨hx,hy⟩,rfl⟩
  exact ⟨⟨into_stalk f X A s ha hx,into_stalk f Y B s hb hy⟩,a,rfl⟩

def SplitAt (x : Schemes.Point S) : Prop :=
  StrictAt f X Y A B (Schemes.origin x) ∧ Decomposed (partImage f X Y (Schemes.origin x))

end SharpPeriods.MixedStalks
