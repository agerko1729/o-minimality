module

public import PeriodCurveWeights.Generation
public import PeriodCurveWeights.Projection

@[expose] public section

/-!
# Degree-one mixed structures on products with arbitrary nonempty closed markings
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

open Cycles.Transport (pair)
open DeligneExcision (move)
open RelativeBetti (Cohomology pull)
open CurveProducts (px py prod)
variable {P A B:Site} (f:P.Map A) (g:P.Map B)

theorem product [PathConnectedSpace (Point A.X)] [PathConnectedSpace (Point B.X)]
    (e:IsHomeomorph (prod f g)) (w:P.M=prod f g ⁻¹' (A.M×ˢB.M)) (x:A.M) (y:B.M)
    (s:defect A=0) (t:defect B=0) : defect P=0 := by
  let r := e.homeomorph (prod f g)
  let p : pair P.M⟶pair (A.M×ˢB.M) := move ⟨r,r.continuous⟩ (fun _ b => w.subset b)
  let q : pair (A.M×ˢB.M)⟶pair P.M := move ⟨r.symm,r.symm.continuous⟩ (by
    intro z h
    apply w.symm.subset
    change r (r.symm z)∈A.M×ˢB.M
    rwa [r.apply_symm_apply])
  let a : pair (absolute P).M⟶pair (clearMarks (X:=Point A.X) (Y:=Point B.X)) :=
    move ⟨r,r.continuous⟩ (fun _ h => h.elim)
  let d := DeligneMarked.arrow (forget P).hom (forget P).marked
  have j : d≫p=a≫changeMarks A.M B.M := by apply Cycles.Transport.pair_ext;ext z;rfl
  have k : p≫q=𝟙 _ := by apply Cycles.Transport.pair_ext;ext z;exact r.symm_apply_apply z
  have l : p≫px A.M B.M=DeligneMarked.arrow f.hom f.marked := by apply Cycles.Transport.pair_ext;ext z;rfl
  have m : p≫py A.M B.M=DeligneMarked.arrow g.hom g.marked := by apply Cycles.Transport.pair_ext;ext z;rfl
  have u (T:Site) (n:defect T=0) (i:P.Map T) (z:T.H 1) : i.betti 1 z∈known P :=
    le_iSup (fun v:CurveComparisons.From maximal P => (v.2.betti 1).range) ⟨⟨T,n⟩,i⟩ ⟨z,rfl⟩
  apply (criterion P).mpr
  apply top_unique
  intro v _
  let z := pull 1 q v
  let b := pull 1 (sliceX A.M B.M x y) z
  let c := pull 1 (sliceY A.M B.M x y) z
  let y' := f.betti 1 b+g.betti 1 c
  have h : y'∈known P := (known P).add_mem (u A s f b) (u B t g c)
  have i : pull 1 p z=v := by
    rw [show pull 1 p z=pull 1 (p≫q) v from LinearMap.congr_fun (DeligneExceptional.pull_comp ..).symm v,k]
    simp [RelativeBetti.pull]
  have δ : strip P y'=strip P v := by
    have h := congrArg (pull 1 a) (projection A.M B.M x y z)
    change (pull 1 a ∘ₗ pull 1 (changeMarks A.M B.M)) (pull 1 (px A.M B.M) b+pull 1 (py A.M B.M) c)=
      (pull 1 a ∘ₗ pull 1 (changeMarks A.M B.M)) z at h
    rw [←DeligneExceptional.pull_comp,←j,DeligneExceptional.pull_comp,LinearMap.comp_apply,LinearMap.comp_apply,i] at h
    have z' : pull 1 p (pull 1 (px A.M B.M) b+pull 1 (py A.M B.M) c)=y' := by
      unfold y' Site.Map.betti
      rw [←l,←m,DeligneExceptional.pull_comp,DeligneExceptional.pull_comp,map_add];rfl
    rw [z'] at h
    exact h
  exact Submodule.mem_sup.mpr ⟨v-y',contains P (LinearMap.mem_ker.mpr (by rw [map_sub,δ,sub_self])),y',h,sub_add_cancel ..⟩


end SharpPeriods.CurveWeights
