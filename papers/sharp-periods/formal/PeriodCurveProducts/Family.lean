module

public import PeriodCurveProducts.Projection

@[expose] public section

/-!
# Admissibility from a product description at a point on each path component
-/

noncomputable section

namespace SharpPeriods.CurveProducts

open Set Function CategoryTheory
open PathCocycles (Arc Closed Primitive)
open PathHomology (Returns Cocycle marked)
open Cycles.Transport (pair)
open scoped Classical Topology
set_option autoImplicit false

open Schemes (Point Space)
open AlgebraicGeometry
open GeometricPeriods (Pair)
open CurveVariation (Sources Equal intrinsic family horizontalIn)
open DeligneSystems (Admissible)
open scoped Schemes
variable {S:Space} [Smooth S.hom] {ι:Type} [Fintype ι] {P:Pair S} {Q:ι→Pair S}
  [IsSeparated P.p.left] [∀i,IsSeparated (Q i).p.left] (f:∀i,CurveVariation.Map P (Q i))
def Products := ∀x:Point S,∃y,Joined y x ∧ ∃i j,Product ((f i).restrict y) ((f j).restrict y)

omit [Fintype ι] in
theorem sufficient (h:Products f) : Sources f := by
  intro x
  obtain ⟨y,b,i,j,w⟩ := h x
  refine ⟨y,b,?_⟩
  have e : SaitoDiagrams.left (horizontalIn f) y=fun t => ((f t).restrict y).betti 1 :=
    funext (fun t => (f t).computes y)
  rw [e];apply top_unique
  erw [←product_span w]
  exact sup_le (le_iSup (fun t => (((f t).restrict y).betti 1).range) i)
    (le_iSup (fun t => (((f t).restrict y).betti 1).range) j)

theorem variation (h:Products f) (u:∀i,Equal (Q i)) {r t:ι→ℕ}
    (a:∀i,Admissible (family u i) (r i) (t i)) :
    ∃s:Equal P,Admissible (intrinsic P s) 0 3 := by
  obtain ⟨s,_,v⟩ := CurveVariation.verified.source f u (sufficient f h)
  exact ⟨s,v _ _ a⟩


end SharpPeriods.CurveProducts
