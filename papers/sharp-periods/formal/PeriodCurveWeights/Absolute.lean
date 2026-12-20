module

public import PeriodCurveWeights.Curve

@[expose] public section

/-!
# Universal nonnegative weights are inverse images of the absolute weights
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

variable {A B:Site}
def underlying (g:A.Map B) : (absolute A).Map (absolute B) := ⟨g.hom,fun _ h => h.elim⟩
theorem square (g:A.Map B) : (strip A).comp (g.betti 1)=((underlying g).betti 1).comp (strip B) := by
  have u : (forget A).comp g=(underlying g).comp (forget B) := by
    have e : ∀v t:(absolute A).Map B,v.hom=t.hom → v=t := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl;rfl
    exact e _ _ ((Category.id_comp g.hom).trans (Category.comp_id g.hom).symm)
  exact ((Site.Map.comp_eq _ _ _).symm.trans (congrArg (Site.Map.betti 1) u)).trans (Site.Map.comp_eq _ _ _)

theorem relative (A:Site) (k:ℤ) (h:0≤k) : W A k=(W (absolute A) k).comap (strip A) := by
  apply le_antisymm (CurvePullbacks.natural (forget A) true k)
  intro x a
  apply (Submodule.mem_iInf _).mpr
  intro f
  let B := f.1.val
  let g : Test (absolute A) := ⟨⟨absolute B,f.1.prop⟩,underlying f.2⟩
  have u := (Submodule.mem_iInf _).mp (show strip A x∈W (absolute A) k from a) g
  change f.2.betti 1 x∈(original B f.1.prop).W k
  erw [curve_weights B f.1.prop k h]
  change ((strip B).comp (f.2.betti 1)) x∈(original (absolute B) f.1.prop).W k
  erw [square f.2]
  exact u

theorem contains (A:Site) : (strip A).ker≤W A 0 := by
  rw [relative A 0 le_rfl]
  exact Submodule.comap_mono bot_le


end SharpPeriods.CurveWeights
