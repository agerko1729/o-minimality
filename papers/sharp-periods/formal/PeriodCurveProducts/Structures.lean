module

public import PeriodCurveProducts.Projection

@[expose] public section

/-!
# Mixed filtrations on products of admissible fibers
-/

noncomputable section

namespace SharpPeriods.CurveProducts

open Set Function CategoryTheory
open PathCocycles (Arc Closed Primitive)
open PathHomology (Returns Cocycle marked)
open Cycles.Transport (pair)
open scoped Classical Topology
set_option autoImplicit false

open Schemes (Point along)
open CurveComparisons (Site)
open CurvePullbacks (defect)
open DeligneExcision (move)
open RelativeBetti (pull)
open scoped Schemes
variable {P A B:Site} (f:P.Map A) (g:P.Map B)
variable {f g}
theorem closed (h:Product f g) (a:defect A=0) (b:defect B=0) : defect P=0 := by
  let J : Bool → Site := Bool.rec A B
  let v : ∀i,P.Map (J i) := Bool.rec f g
  apply CurveVariation.generated v (Bool.rec a b)
  apply top_unique
  rw [←product_span h]
  exact sup_le (le_iSup (fun i => ((v i).betti 1).range) false)
    (le_iSup (fun i => ((v i).betti 1).range) true)

def Compatible (A B:Site) := (A.M=∅ ∧ B.M=∅) ∨ (A.M.Nonempty ∧ IsPathConnected B.M)

theorem anchored [PathConnectedSpace (Point A.X)] [PathConnectedSpace (Point B.X)]
    (v:Compatible A B) : Nonempty (Slices A.M B.M) := by
  rcases v with ⟨a,b⟩|⟨⟨x,p⟩,s⟩
  · rw [a,b];exact ⟨⟨Classical.arbitrary _,Classical.arbitrary _,by simp,by simp,by simp⟩⟩
  obtain ⟨y,q⟩ := s.nonempty
  exact ⟨⟨x,y,fun _ => p,fun _ => q,fun t r => s.joinedIn y q t r⟩⟩


end SharpPeriods.CurveProducts
