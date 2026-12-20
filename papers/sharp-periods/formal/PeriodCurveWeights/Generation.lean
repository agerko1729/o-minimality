module

public import PeriodCurveWeights.Absolute
public import PeriodCurveWeights.Low

@[expose] public section

/-!
# Sufficiency of generation modulo weight zero
-/

noncomputable section

namespace SharpPeriods.CurveWeights

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveComparisons (Site curve Agrees Sends)
open DeligneClosedSupports (complex)
open MixedSubobjects (ofMixed)
open CurveClosures (Narrow)
open CurveDetection (sub map)
open DeligneGeometry (Mixed)
open CurvePullbacks (Test step flag W F defect maximal arrow mixed)
open DeligneClosedSupports (Algebraic)

open CurveComparisons (From)
variable (A:Site)
def known := ⨆i:From maximal A,(i.2.betti 1).range

theorem criterion : defect A=0 ↔ W A 0⊔known A=⊤ := by
  constructor
  · intro p;rw [show known A=⊤ from (CurveComparisons.known maximal A p).1,sup_top_eq]
  intro u
  obtain ⟨Z,h,d⟩ := CurvePullbacks.decisive A
  let f := CurvePullbacks.test A Z h
  let H := ofMixed (mixed f)
  let s := arrow f
  let B := (W A 0).map s
  have b : H.Sub B := low f B (Submodule.map_le_iff_le_comap.mpr (CurvePullbacks.pull A d 0).1.le)
    ((f.2.rational 1).push ((CurvePullbacks.filtered A).2.2 0))
  let C (j:From maximal A) := (j.2.betti 1).range
  have t (j:From maximal A) : H.Sub ((C j).map s) := by
    let g : Test j.1.val := ⟨f.1,f.2.comp j.2⟩
    have v := (CurvePullbacks.agrees j.1.val j.1.prop).2 g
    have p := (MixedSubobjects.mixed v).range
    change H.Sub ((f.2.comp j.2).betti 1).range at p
    rwa [Site.Map.comp_eq,LinearMap.range_comp] at p
  obtain ⟨n,q,e⟩ := CurveComparisons.extract C
  have w (I:Finset (Fin n)) : H.Sub (B⊔(⨆i∈I,(C (q i)).map s)) := by
    induction I using Finset.induction_on with
    | empty => simpa using b
    | @insert i J _ r => rw [Finset.iSup_insert,sup_left_comm];exact (t _).sup r
  have x := w Finset.univ
  simp only [Finset.mem_univ,iSup_pos] at x
  have m : (⨆i,C (q i))=known A := e
  unfold B at x
  rw [←Submodule.map_iSup,m,←Submodule.map_sup,u,Submodule.map_top] at x
  exact (CurvePullbacks.number A d).2.mp x


end SharpPeriods.CurveWeights
