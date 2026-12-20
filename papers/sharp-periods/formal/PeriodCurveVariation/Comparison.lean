module

public import PeriodCurveVariation.Transport

@[expose] public section

/-!
# One regular comparison on each path component
-/

noncomputable section

namespace SharpPeriods.CurveVariation

open Set Function CategoryTheory AlgebraicGeometry Schemes
open GeometricPeriods (Pair)
open DeligneGeometry (Mixed)
open DeligneStrata (Structure)
open DeligneSystems (Admissible)
open CurveComparisons (Site curve Detected Spanned)
open CurvePullbacks (W F maximal defect structureOf)
open DeligneCurveDimension (Small)
open scoped Classical Schemes Topology
set_option autoImplicit false

open MixedProducts (Generates Separates)
open SaitoDiagrams (left right Lifts Tests Generated Induced)
variable {S:Space} [Smooth S.hom] {ι:Type} [Fintype ι] {P:Pair S} {Q:ι→Pair S}
  [IsSeparated P.p.left] [∀i,IsSeparated (Q i).p.left]
  (f:∀i,Map P (Q i)) (g:∀i,Map (Q i) P)
  (u:∀i,Equal (Q i)) {r t:ι→ℕ}
abbrev horizontalIn := fun i => (f i).horizontal
abbrev horizontalOut := fun i => (g i).horizontal
abbrev family := fun i => intrinsic (Q i) (u i)
def Sources := ∀x:Point S,∃y,Joined y x ∧ Generates (left (horizontalIn f) y)
def TestsAt := ∀x:Point S,∃y,Joined y x ∧ Separates (right (horizontalOut g) y)

theorem source (s:Sources f) : ∃h:Equal P,Generated (horizontalIn f) (family u) (intrinsic P h) := by
  have a : SaitoDiagrams.Spans (horizontalIn f) := by
    intro x;obtain ⟨_,⟨γ⟩,v⟩ := s x
    exact transmits _ γ v
  have h : Equal P := by
    intro x
    apply generated (fun i => (f i).restrict x) (fun i => u i x)
    have e : left (horizontalIn f) x=fun i => ((f i).restrict x).betti 1 := funext fun i => (f i).computes x
    exact e ▸ a x
  exact ⟨h,SaitoDiagrams.generated _ ⟨a,fun i => respects h (u i) (f i)⟩⟩

theorem target (s:TestsAt g) (h:Equal P) : Induced (horizontalOut g) (intrinsic P h) (family u) := by
  have a : SaitoDiagrams.Detects (horizontalOut g) := by
    intro x;obtain ⟨_,⟨γ⟩,v⟩ := s x
    exact reflects _ γ v
  exact SaitoDiagrams.induced _ ⟨a,fun i => respects (u i) h (g i)⟩


end SharpPeriods.CurveVariation
