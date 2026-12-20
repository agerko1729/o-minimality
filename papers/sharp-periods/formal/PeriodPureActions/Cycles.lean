module

public import PeriodPureGraded
public import PeriodPureFibers

@[expose] public section

/-! # Geometric pullback on filtered Čech cycles -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded


variable {m : ℕ} {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : AlgebraicPairs.Covering m K} {B : AlgebraicPairs.Covering m L}
  [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ L (B.ring i)]
  (a : RelativeBase.Arrow u A B) (d : Plain A) (e : Plain B)
  {k : ℕ} {j : ℤ}

abbrev filtered (A : AlgebraicPairs.Covering m K)
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)] (k : ℕ) (j : ℤ) :=
  cycles (filtration (rings A)) k j

def encode (x : filtered A k j) : A.cochains.cycles k :=
  ⟨AlgebraicBundleOrdinary.complete A x.val.val,complete_cycle A d x.val x.prop.1⟩

theorem encoded (x : filtered A k j) : ordinary A (encode d x).val = x.val.val :=
  AlgebraicBundleOrdinary.right A d _

theorem represents (x : filtered A k j) : relative A d (A.cochains.classOf k (encode d x)) =
    (PureGraded.cls _ k j x).val := by
  rw [class_eq]
  apply Subtype.ext
  exact (congrArg (rings A).rel.cls (Subtype.ext (encoded d x))).trans (cls_eq ..).symm

include e in
theorem cell (x : filtered A k j) (i n) :
    ordinary B (a.cycles k (encode d x)).val i n = (a.atNode i).pull n (x.val.val i n) := by
  have h := (a.atNode i).lifts (a.along i) (AlgebraicBundleCech.first A (encode d x).val n i)
  rw [encoded] at h
  exact unique_lift (e i) (AlgebraicBundleCech.first B _ n i) h

def transport (x : filtered A k j) : filtered B k j := by
  let y := a.cycles k (encode d x)
  refine ⟨cocycle B e y,grade B e y,fun i n h => ?_⟩
  change ordinary B y.val i n = 0
  rw [cell a d e x i n,x.prop.2 i n h,map_zero]

theorem component (x : filtered A k j) (i n) :
    (transport a d e x).val.val i n = (a.atNode i).pull n (x.val.val i n) :=
  cell a d e x i n

theorem induced (x : filtered A k j) : relative B e (a.induced k (A.cochains.classOf k (encode d x))) =
    (PureGraded.cls _ k j (transport a d e x)).val := by
  rw [a.induced_class,class_eq]
  exact Subtype.ext (cls_eq _ k j (transport a d e x)).symm

end SharpPeriods.PureActions
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded


open Schemes
variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space} {p : X ⟶ affine K} {b : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {f : W ⟶ Z} {D : Cover Z m} {u : K →ₐ[ℂ] L}
  (a : CoverMap p b C q f D u) (T : Regions C b) (U : Regions D f)
  {k : ℕ} {j : ℤ}

def liftCycle (x : cycles (filtration (diagram T p)) k j) :
    cycles (filtration (diagram U q)) k j :=
  transport (a.algebraic T U) (plain T p) (plain U q) x

theorem cover_cell (x : cycles (filtration (diagram T p)) k j) (i n) :
    (liftCycle a T U x).val.val i n = ((a.algebraic T U).atNode i).pull n (x.val.val i n) :=
  component (a.algebraic T U) (plain T p) (plain U q) x i n

theorem projected (z : T.Cohomology p k) :
    U.restricted q (a.change T U z) = (a.algebraic T U).induced k (T.restricted p z) :=
  (a.algebraic T U).square_induced (Embeddings.generators _) (Embeddings.generators _) k z

theorem change (x : cycles (filtration (diagram T p)) k j) (z : T.Cohomology p k)
    (hz : underlying T p z = (PureGraded.cls _ k j x).val) :
    underlying U q (a.change T U z) = (PureGraded.cls _ k j (liftCycle a T U x)).val := by
  have e : T.restricted p z = (T.covering p).cochains.classOf k (encode (plain T p) x) := by
    apply AlgebraicBundleOrdinary.injective (T.covering p) (plain T p)
    rw [represents (plain T p) x]
    exact hz
  unfold underlying
  rw [projected,e]
  exact induced (a.algebraic T U) (plain T p) (plain U q) x

theorem action [Mono b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    (x : cycles (filtration (diagram T p)) k j) :
    ∃z : T.Cohomology p k,underlying T p z = (PureGraded.cls _ k j x).val ∧
      underlying U q (a.change T U z) = (PureGraded.cls _ k j (liftCycle a T U x)).val := by
  obtain ⟨z,hz⟩ := (all_classes T p k).2 (PureGraded.cls _ k j x).val
  exact ⟨z,hz,change a T U x z hz⟩

end SharpPeriods.PureActions
