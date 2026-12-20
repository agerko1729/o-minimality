module

public import PeriodMixedStrictness.Morphism
public import PeriodGeometricComparison

@[expose] public section

/-!
# From one-way inclusions to a strict comparison on every algebraic open
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry GeometricPeriods HodgeBundles
open Hodge.Decomposition RationalHodge
open scoped AlgebraicGeometry Schemes
variable {S S' : Schemes.Space} [Smooth S.hom] [Smooth S'.hom]
  {P : Pair S} {Q : Pair S'} {l : ℕ} {k : ℕ → ℤ}

variable (H J : System P l k) (e : H.D.M ≅ J.D.M)

def Included : Prop :=
  (∀ i, MixedComparison.move e (H.B.W i) ≤ J.B.W i) ∧
  ∀ p, MixedComparison.move e (H.B.G p) ≤ J.B.G p

def Compatible : Prop :=
  (∀ x i, H.weight x i ≤ J.weight x i) ∧ ∀ x p, H.hodge x p ≤ J.hodge x p

abbrev System.induced (i : Fin l) (p : ℤ) := H.B.H i (index H.D H.B i p)

structure Matches : Prop where
  comparison : GeometricComparison.IsComparison J.D H.D e
  weight : ∀ i, MixedComparison.Strict e (H.B.W i) (J.B.W i)
  hodge : ∀ p, MixedComparison.Strict e (H.B.G p) (J.B.G p)
  graded : ∀ i p, MixedComparison.Strict e (H.induced i p) (J.induced i p)

variable {H J e}

theorem included (h : Matches H J e) : Included H J e := by
  have a (X : Part H.D.M) (Y : Part J.D.M) (u : MixedComparison.Strict e X Y) :
      MixedComparison.move e X ≤ Y := by
    intro U
    rw [MixedComparison.maps]
    exact (u U.val).le
  exact ⟨fun i => a _ _ (h.weight i),fun p => a _ _ (h.hodge p)⟩

theorem compatible (h : GeometricComparison.IsComparison J.D H.D e) (a : Included H J e) :
    Compatible H J := by
  have b (X : Part H.D.M) (Y : Part J.D.M) (g : MixedComparison.move e X ≤ Y) (x) :
      X.space H.D.identify x ≤ Y.space J.D.identify x := by
    rw [← MixedComparison.same_space h]
    exact Part.le_space _ _ _ g x
  exact ⟨fun x i => b _ _ (a.1 i) x,fun x p => b _ _ (a.2 p) x⟩

theorem equal (a : Compatible H J) (x : Schemes.Point S) :
    (∀ i, H.weight x i = J.weight x i) ∧ ∀ p, H.hodge x p = J.hodge x p := by
  have m : Filtered H J x x LinearMap.id := ⟨integral _,a.1 x,a.2 x⟩
  have h := strict m
  simpa only [Submodule.map_id,LinearMap.range_id,inf_top_eq] using And.intro h.weight h.hodge

theorem compares (h : GeometricComparison.IsComparison J.D H.D e) (a : Compatible H J) :
    Matches H J e where
  comparison := h
  weight i := (MixedComparison.part_iff h _ _).mpr fun x => (equal a x).1 i
  hodge p := (MixedComparison.part_iff h _ _).mpr fun x => (equal a x).2 p
  graded i p := by
    refine (MixedComparison.part_iff h _ _).mpr fun x => ?_
    unfold System.induced
    rw [fiber _ _ H.graded,fiber _ _ J.graded]
    change H.weight x i.castSucc ⊔ (H.weight x i.succ ⊓ H.hodge x p) =
      J.weight x i.castSucc ⊔ (J.weight x i.succ ⊓ J.hodge x p)
    rw [(equal a x).1,(equal a x).1,(equal a x).2]

theorem iff_included (h : GeometricComparison.IsComparison J.D H.D e) :
    Matches H J e ↔ Included H J e := ⟨included,fun a => compares h (compatible h a)⟩

theorem comparison (u : AlgebraicBundle.RegularSingular H.D.F) (v : AlgebraicBundle.RegularSingular J.D.F) :
    (∃! e, Matches H J e) ↔ Compatible H J := by
  refine ⟨fun ⟨_,h,_⟩ => compatible h.comparison (included h),fun a => ?_⟩
  obtain ⟨e,he,hu⟩ := GeometricComparison.verified.comparison J.D H.D v u
  exact ⟨e,compares he a,fun t ht => hu t ht.comparison⟩

end SharpPeriods.MixedStrictness
