module

public import PeriodGraphProduct.Integral
public import PeriodCompactHodge

@[expose] public section

/-!
# Stability of the actual scheme pair in all degrees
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

include D
variable [T2Space Y]
theorem tube (U : Set (Point T)) [ContractibleSpace U] (x : Point T) (hx : x∈U) (k : ℕ) :
    IsIso ((integral k).map ((family p i).insert hx)) := by
  have _ : IsIso ((integral k).map (insertion (along p) (Subtype.val : U → Point T) ⟨x,hx⟩ (range (along i)))) :=
    D.equivalence (⟨Subtype.val,continuous_subtype_val⟩ : C(U,Point T)) ⟨x,hx⟩ k
  have _ : IsIso ((integral k).map ((family p i).ins hx)) := by
    have h := ((integral k).congr_map (Local.tube_insert p i U x hx)).trans
      ((integral k).map_comp (insertion (along p) (Subtype.val : U → Point T) ⟨x,hx⟩ (range (along i))) (Local.tubeIso p i U).hom)
    exact h.symm ▸ inferInstanceAs (IsIso ((integral k).map
      (insertion (along p) (Subtype.val : U → Point T) ⟨x,hx⟩ (range (along i))) ≫ (integral k).map (Local.tubeIso p i U).hom))
  rw [Family.insert,Functor.map_comp];infer_instance

theorem invariant : Local.Invariant (family p i) where
  tubes x W hW := by
    obtain ⟨U,h,g,_,c⟩ := Local.metric_basis x W hW
    have := c
    exact ⟨U,h,g,tube p i D U⟩
  paths γ j k := by
    have := Local.interval
    exact D.equivalence γ.toContinuousMap j k

variable [LocallyOfFiniteType A.hom] [CompactSpace A.left] [IsClosedImmersion i.left]
abbrev pair (k : ℕ) : Pair T := ⟨A,Z,p,i,k,(invariant p i D).stable⟩


end SharpPeriods.GraphProduct
