module

public import PeriodCurveProducts.Structures
public import PeriodProjectiveMotion.Product

@[expose] public section

/-!
# The product of actual closed complex scheme pairs
-/

noncomputable section

namespace SharpPeriods.CurveProducts

open Set Function CategoryTheory
open PathCocycles (Arc Closed Primitive)
open PathHomology (Returns Cocycle marked)
open Cycles.Transport (pair)
open scoped Classical Topology
set_option autoImplicit false

open AlgebraicGeometry Schemes
open CurveComparisons (Site)
open CurvePullbacks (defect)
open ProjectiveMotion (ambient base target product)
open scoped Schemes
variable (A B:Site)

def multiply : Site := by
  let p := base A.X B.X
  let q := target A.X B.X
  have : LocallyOfFiniteType p.left := inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom B.X.hom))
  have : IsSeparated p.left := inferInstanceAs (IsSeparated (Limits.pullback.fst A.X.hom B.X.hom))
  have : QuasiCompact B.X.hom := by infer_instance
  have : QuasiCompact p.left := inferInstanceAs (QuasiCompact (Limits.pullback.fst A.X.hom B.X.hom))
  have : LocallyOfFiniteType (ambient A.X B.X).hom := by rw [←p.w]; infer_instance
  have : IsSeparated (ambient A.X B.X).hom := by rw [←p.w]; infer_instance
  have : CompactSpace (ambient A.X B.X).left := QuasiCompact.compactSpace_of_compactSpace p.left
  refine ⟨ambient A.X B.X,(along p ⁻¹' A.M)∩(along q ⁻¹' B.M),?_⟩
  obtain ⟨U,u⟩ := A.closed.pull p
  obtain ⟨V,v⟩ := B.closed.pull q
  exact ⟨U⊓V,congrArg₂ (·∩·) u v⟩

def first : (multiply A B).Map A := ⟨base A.X B.X,fun _ h => h.1⟩
def second : (multiply A B).Map B := ⟨target A.X B.X,fun _ h => h.2⟩
variable [PathConnectedSpace (Point A.X)] [PathConnectedSpace (Point B.X)]
theorem cartesian (r:Compatible A B) : Product (first A B) (second A B) :=
  ⟨(product A.X B.X).isHomeomorph,rfl,inferInstance,inferInstance,anchored r⟩
theorem stable (r:Compatible A B) (s:defect A=0) (t:defect B=0) :
    PathConnectedSpace (Point (multiply A B).X) ∧ defect (multiply A B)=0 :=
  ⟨(product A.X B.X).symm.pathConnectedSpace,closed (cartesian A B r) s t⟩


end SharpPeriods.CurveProducts
