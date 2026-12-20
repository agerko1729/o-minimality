module

public import PeriodCurvePullbacks.Supports

@[expose] public section

/-!
# Filtrations defined by restriction to all marked curves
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

variable {A B:Site}

def step (Z:A.Data 1) (b:Bool) := if b then Z.W else Z.F
def via (f:Test A) (b:Bool) (i:ℤ) := (step (mixed f) b i).comap (arrow f)
def flag (A:Site) (b:Bool) (i:ℤ) := ⨅f:Test A,via f b i
abbrev W (A:Site) := flag A true
abbrev F (A:Site) := flag A false

theorem natural (f:A.Map B) (b:Bool) (i:ℤ) : flag B b i≤(flag A b i).comap (f.betti 1) := by
  intro x h
  apply (Submodule.mem_iInf _).mpr
  intro g
  let d : Test B := ⟨g.1,g.2.comp f⟩
  have t := (Submodule.mem_iInf _).mp h d
  change (g.2.comp f).betti 1 x∈step (mixed g) b i at t
  rwa [Site.Map.comp_eq] at t

theorem respects {Z:A.Data 1}{Y:B.Data 1}{v:A.H 1 →ₗ[ℂ] B.H 1} (u:Z.Maps Y v) (b:Bool) (i:ℤ) :
    step Z b i≤(step Y b i).comap v := by
  cases b
  · exact u.hodge i
  exact u.weight i

theorem faithful {Z:A.Data 1}{Y:B.Data 1}{v:A.H 1 →ₗ[ℂ] B.H 1}
    (u:Z.Maps Y v) (w:Injective v) (b:Bool) (i:ℤ) : step Z b i=(step Y b i).comap v := by
  obtain ⟨a,c⟩ := SaitoPresentations.induced u w
  cases b
  · exact congrFun c i
  exact congrFun a i

theorem forced {Z:A.Data 1}(t:Sends (curve 1) A Z) (b:Bool) (i:ℤ) : step Z b i=flag A b i := by
  obtain ⟨T,h,e⟩ := CurveDetection.detects A
  let g := test A T h
  exact le_antisymm (le_iInf (fun f => respects (t f) b i)) (iInf_le_of_le g (faithful (t g) e b i).ge)


end SharpPeriods.CurvePullbacks
