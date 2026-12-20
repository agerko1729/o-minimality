module

public import PeriodCurvePullbacks
public import PeriodDeligneCurveWeights

@[expose] public section

/-!
# The kernel of restriction to absolute cohomology has weight zero
-/

noncomputable section

namespace SharpPeriods.CurveWeights

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small curves)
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

variable (A:Site)
abbrev absolute : Site := {A with M:=∅,closed:=DeligneClosedSupports.finite finite_empty}
def forget : (absolute A).Map A := ⟨𝟙 _,fun _ h => h.elim⟩
abbrev strip := (forget A).betti 1
abbrev original (s:Small A.X) := (curve 1).mixed ⟨A,s⟩

theorem kernel (s:Small A.X) : (strip A).ker≤(original A s).W 0 := by
  let R := DeligneCurveSheets.sheets (curves s) A.closed
  rw [show (original A s).W 0=(DeligneCurveWeights.all R 1).ker from DeligneCurveWeights.W₀ (curves s) A.closed R]
  intro v a
  change strip A v=0 at a
  apply LinearMap.mem_ker.mpr
  funext i
  let f := DeligneMarked.arrow (M:=(∅:Set (Point A.X))) (N:=∅) (R.f i) (fun _ h => h.elim)
  let g := DeligneMarked.arrow (forget A).hom (forget A).marked
  have p : (RelativeBetti.pull 1 f).comp (strip A)=DeligneCurveWeights.bare R 1 i := by
    change (RelativeBetti.pull 1 f).comp (RelativeBetti.pull 1 g)=RelativeBetti.pull 1 _
    erw [←DeligneExceptional.pull_comp]
    rfl
  exact ((LinearMap.congr_fun p v).symm.trans (congrArg (RelativeBetti.pull 1 f) a)).trans (map_zero _)

theorem curve_weights (s:Small A.X) (k:ℤ) (h:0≤k) :
    (original A s).W k=((original (absolute A) s).W k).comap (strip A) := by
  let f := strip A
  let U := (original A s).W k
  let V := (original (absolute A) s).W k
  have e : U.map f=V⊓f.range := ((curve 1).maps (A:=⟨absolute A,s⟩) (B:=⟨A,s⟩) (forget A) |>.strict k).2
  change U=V.comap f
  have j : f.ker≤U := (kernel A s).trans ((original A s).up h)
  rw [←sup_eq_left.mpr j,←Submodule.comap_map_eq,e,Submodule.comap_inf]
  exact inf_eq_left.mpr (fun x _ => ⟨x,rfl⟩)


end SharpPeriods.CurveWeights
