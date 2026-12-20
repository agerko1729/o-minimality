module

public import PeriodCurveVariation.Arrows

@[expose] public section

/-!
# Generation by regular pullbacks from known fibers forces the rank equality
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

open CurveComparisons (From extend Extends)
open MixedProducts (Generates)
variable {ι:Type} {A:Site} {B:ι→Site}

theorem generated (f:∀i,A.Map (B i)) (u:∀i,defect (B i)=0)
    (s:Generates (fun i => (f i).betti 1)) : defect A=0 := by
  have w : Spanned maximal A := by
    apply top_unique
    rw [←s]
    exact iSup_le (fun i => le_iSup (fun g:From maximal A => (g.2.betti 1).range) ⟨⟨B i,u i⟩,f i⟩)
  have p := CurvePullbacks.verified.initial
  have v : Detected maximal A := by
    apply bot_unique
    rw [←CurveDetection.detected A]
    refine le_iInf (fun i => iInf_le (fun g:CurveComparisons.To maximal A => (g.2.betti 1).ker)
      ⟨⟨i.1.val,(p i.1).choose⟩,i.2⟩)
  have t : Extends (curve 1) (extend maximal) := by
    intro j
    obtain ⟨e,h⟩ := p j
    obtain ⟨l,b⟩ := CurveComparisons.extends_initial maximal ⟨j.val,e⟩
    exact ⟨l,b.trans h⟩
  exact (CurvePullbacks.largest _ t ⟨A,w,v⟩).choose

variable {S:Space} [Smooth S.hom] {P Q:Pair S} [IsSeparated P.p.left] [IsSeparated Q.p.left]
theorem respects (h:Equal P) (t:Equal Q) (g:Map P Q) :
    DeligneDescentFlags.Maps g.horizontal (intrinsic Q t) (intrinsic P h) := by
  intro x
  rw [g.computes]
  exact maximal.maps (A:=⟨site P x,h x⟩) (B:=⟨site Q x,t x⟩) (g.restrict x)


end SharpPeriods.CurveVariation
