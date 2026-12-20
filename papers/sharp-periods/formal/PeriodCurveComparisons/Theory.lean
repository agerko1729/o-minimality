module

public import PeriodCurveComparisons.Sites

@[expose] public section

/-!
# Class of functorial comparison objects and its full subcategory of curves
-/

noncomputable section

namespace SharpPeriods.CurveComparisons

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open DeligneMarked (Mark arrow)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Small curves)
open DeligneExceptional (pair)
open DeligneGeometry (Mixed)
open RelativeBetti (pull)
open SaitoExact (RationalMap)
open MixedProducts (Generates Separates)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open scoped Schemes Classical Topology
set_option autoImplicit false


structure Theory (k : ℕ) where
  objects : Set Site
  mixed : ∀A:objects,A.val.Data k
  effective : ∀A,Effective (mixed A)
  graded : ∀A,All (mixed A)
  maps : ∀{A B:objects}(f:A.val.Map B.val),(mixed B).Maps (mixed A) (f.betti k)

def curve (k : ℕ) : Theory k where
  objects := {A | Small A.X}
  mixed A := DeligneCurves.mixed (curves A.prop) A.val.closed k
  effective A := (DeligneCurves.intrinsic (curves A.prop) A.val.closed k).effective
  graded A := (DeligneCurves.intrinsic (curves A.prop) A.val.closed k).graded
  maps f := DeligneCurves.maps _ _ _ _ f.hom f.marked k

variable {k : ℕ} (S : Theory k) (A : Site)
abbrev From := ΣB:S.objects,A.Map B.val
abbrev To := ΣB:S.objects,B.val.Map A
def Spanned := (⨆f:From S A,(f.2.betti k).range)=⊤
def Detected := (⨅f:To S A,(f.2.betti k).ker)=⊥
def Enclosed := Spanned S A ∧ Detected S A
def Receives (Z : A.Data k) := ∀f:From S A,(S.mixed f.1).Maps Z (f.2.betti k)
def Sends (Z : A.Data k) := ∀f:To S A,Z.Maps (S.mixed f.1) (f.2.betti k)
def Agrees (Z : A.Data k) := Receives S A Z ∧ Sends S A Z

theorem known (m : A∈S.objects) : Enclosed S A := by
  let c : From S A := ⟨⟨A,m⟩,Site.Map.id A⟩
  let d : To S A := ⟨⟨A,m⟩,Site.Map.id A⟩
  constructor
  · unfold Spanned
    apply top_unique
    apply le_iSup_of_le c
    change ⊤≤((Site.Map.id A).betti k).range
    rw [Site.Map.identity,LinearMap.range_id]
  unfold Detected
  apply bot_unique
  apply iInf_le_of_le d
  change ((Site.Map.id A).betti k).ker≤⊥
  rw [Site.Map.identity,LinearMap.ker_id]

theorem respects (m : A∈S.objects) : Agrees S A (S.mixed ⟨A,m⟩) :=
  ⟨fun f => S.maps (A:=⟨A,m⟩) (B:=f.1) f.2,fun g => S.maps (A:=g.1) (B:=⟨A,m⟩) g.2⟩


end SharpPeriods.CurveComparisons
