module

public import PeriodCurvePullbacks.Universal

@[expose] public section

/-!
# Refinement of any curve test by a closed curve containing its image
-/

noncomputable section

namespace SharpPeriods.CurvePullbacks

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

variable {A:Site} (Z:Closeds A.X.left) (s:Small (source Z)) (f:Test A)
  (w:range f.2.hom.left⊆Z)
include w in
theorem refines (b:Bool) (i:ℤ) : via (test A Z s) b i≤via f b i := by
  let B := f.1.val
  obtain ⟨T,h,a⟩ := CurveDetection.detects B
  let q := map B T
  let p := map A Z
  let F := q.comp f.2
  have c : range F.hom.left⊆Z := range_subset_iff.mpr fun y => w ⟨q.hom.left y,rfl⟩
  have : AlgebraicGeometry.IsReduced (sub B T).X.left := DeligneIrreducibleComponents.reduced T
  obtain ⟨g,l⟩ := DeligneIrreducibleComponents.lifts Z F.hom c
  let r : (sub B T).Map (sub A Z) := ⟨g,fun x j => by
    change along (inclusion Z) (along g x)∈A.M
    have k := F.marked (x:=x) j
    rw [←l,along_comp] at k
    exact k⟩
  have e : r.comp p=F := by
    have ext : ∀v t:(sub B T).Map A,v.hom=t.hom → v=t := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl;rfl
    exact ext _ _ l
  let q' := test B T h
  let p' := test A Z s
  have u := (curve 1).maps (A:=q'.1) (B:=f.1) q
  have v := (curve 1).maps (A:=q'.1) (B:=p'.1) r
  intro x hx
  change f.2.betti 1 x∈step ((curve 1).mixed f.1) b i
  rw [faithful u a]
  change ((q.betti 1).comp (f.2.betti 1)) x∈step (mixed q') b i
  rw [←Site.Map.comp_eq,show q.comp f.2=r.comp p from e.symm,Site.Map.comp_eq]
  exact respects v _ _ hx


end SharpPeriods.CurvePullbacks
