module

public import PeriodCompactMotion.Integral

@[expose] public section

/-!
# Exact transport for cohomology of a fixed ambient space with moving marks
-/

noncomputable section

namespace SharpPeriods.CompactMotion

open Set Filter CategoryTheory
open Cycles.Chains Cycles.Transport RelativeBetti PureCup PureDisk
open RelativePotential (RepresentsForm Potential)
open scoped Classical Topology
set_option autoImplicit false
variable {X Y : TopCat.{0}} {M : Set X} {N : Set Y}
open DeligneRational (dual)
open DelignePairWeights (forget)
open Function (Injective Surjective)
open unitInterval
variable {S A : Type} [TopologicalSpace S] [TopologicalSpace A] {G : Family S A}
  [T2Space X] {n : ℕ}


open Marking (integral move)
structure Claims : Prop where
  points : ∀ {X : TopCat.{0}} [T1Space X] {M : Set X} (m : M.Finite),
    Surjective (DelignePairWeights.pull M 1) ∧ (DelignePairWeights.pull M 1).ker=(endpoint m).range
  move : ∀ {S A : Type} [TopologicalSpace S] [TopologicalSpace A] {G : Family S A}
    {X : TopCat.{0}} [T2Space X] {n : ℕ} (L : Marking G X n) (h : Local.Stable G) {x y : S} (γ : Path x y),
    (∀ p,Marking.move γ h (L.shift x p)=L.shift y p) ∧
    ∀ (f : Raw X 1) (u : diff f=0),Marking.move γ h (L.period x f u)=
      L.period y f u-L.shift y (fun j => integral f ((L.mark j).comp γ.toContinuousMap))

theorem verified : Claims := ⟨fun m => ⟨onto m,kernel m⟩,
  fun L h _ _ γ => ⟨L.flat γ h,fun _ => L.integrated γ h⟩⟩


end SharpPeriods.CompactMotion
