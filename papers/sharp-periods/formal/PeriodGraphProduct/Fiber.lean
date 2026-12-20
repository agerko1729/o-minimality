module

public import PeriodGraphProduct.Stable

@[expose] public section

/-!
# Actual relative homology identifies with the fixed marked fiber
-/

noncomputable section

namespace SharpPeriods.GraphProduct

open Set Function Filter CategoryTheory Topology
open RelativeBetti
open Strata (Pull)
open Geometric (locus pos)
open Descent (level insertion)
open scoped Classical Topology
set_option autoImplicit false
variable {S X B Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {n : ℕ}


open AlgebraicGeometry
open Schemes (Space along Point)
open GeometricPeriods (Pair)
open scoped Schemes
variable {T A Z : Space} [Smooth T.hom] (p : A ⟶ T) (i : Z ⟶ A)
  (D : Product (Y:=Y) (along p) (range (along i)) n)

open CompactMotion (Marking)
def marking : Marking (family p i) (TopCat.of Y) n where
  coord := ⟨fun x => (D.e x).2,D.e.continuous.snd⟩
  mark := D.m
  distinct := D.distinct
  boundary x y e k := by
    change along p y=x at e
    rw [←e]
    exact (D.marked y).mp k

variable (x : Point T)
def homeo : ((family p i).bundle.locus x) ≃ₜ Y where
  toFun z := (D.e z.val).2
  invFun y := ⟨D.e.symm (x,y),D.base _⟩
  left_inv z := by
    apply Subtype.ext
    apply D.e.injective
    exact (D.e.apply_symm_apply _).trans (Prod.ext ((D.first _).trans z.prop).symm rfl)
  right_inv y := congrArg (Prod.snd : Point T × Y → Y) (D.e.apply_symm_apply (x,y))
  continuous_toFun := (D.e.continuous.comp continuous_subtype_val).snd
  continuous_invFun := (D.e.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

def companion : (family p i).bundle.fiber x ≅ Cycles.Transport.pair ((marking p i D).marked x) :=
  Cycles.Transport.ofHomeomorph (homeo p i D x) (fun z => by
    change z.val∈range (along i) ↔ ∃ j,D.m j x=(D.e z.val).2
    rw [D.marked,show along p z.val=x from z.prop])

def iso : (family p i).pair x ≅ Cycles.Transport.pair ((marking p i D).marked x) :=
  ((family p i).iso x).trans (companion p i D x)

theorem compare : (marking p i D).fiber x=(iso p i D x).hom := by
  apply Cycles.Transport.pair_ext
  rfl

theorem isomorphism (k : ℕ) : IsIso ((integral k).map ((marking p i D).fiber x)) := by
  rw [compare];infer_instance

end SharpPeriods.GraphProduct
