module

public import PeriodCurveVariation.Spanning

@[expose] public section

/-!
# Betti generation and separation travel along paths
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

open RelativeBetti.Monodromy (forms)
open SaitoDiagrams (left right)
open MixedProducts (Generates Separates)
variable {S:Space} [Smooth S.hom] {ι:Type} {P:Pair S} {Q:ι→Pair S} {x y:Point S}

theorem transmits (f:∀i,BoundaryProjection.Map (Q i) P) (γ:Path x y) (a:Generates (left f x)) :
    Generates (left f y) := by
  let L := ⨆i,((f i).field y).range
  let m := forms P γ
  have q : ⊤≤L.comap m.toLinearMap := by
    rw [←a]
    refine iSup_le fun i => ?_
    rintro _ ⟨t,rfl⟩
    exact le_iSup (fun j => ((f j).field y).range) i ⟨_,(f i).move γ t⟩
  apply top_unique
  intro v _
  obtain ⟨w,rfl⟩ := m.surjective v
  exact q (Submodule.mem_top (x:=w))

theorem reflects (f:∀i,BoundaryProjection.Map P (Q i)) (γ:Path x y) (a:Separates (right f x)) :
    Separates (right f y) := by
  apply bot_unique
  intro v t
  obtain ⟨w,rfl⟩ := (forms P γ).surjective v
  have c : w∈⨅i,((f i).field x).ker := by
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    apply LinearMap.mem_ker.mpr
    apply (forms (Q i) γ).injective
    rw [map_zero,←(f i).move]
    exact (Submodule.mem_iInf _).mp t i
  have z : w=0 := a.le c
  rw [z,map_zero]
  exact Submodule.zero_mem _


end SharpPeriods.CurveVariation
