module

public import PeriodCurveProducts.Splitting

@[expose] public section

/-!
# Comparison under regular projections inducing a product of closed pairs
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
abbrev prod (x:Point P.X) := (along f.hom x,along g.hom x)
structure Product : Prop where
  homeo : IsHomeomorph (prod f g)
  marks : P.M=prod f g ⁻¹' (A.M×ˢB.M)
  fst : PathConnectedSpace (Point A.X)
  snd : PathConnectedSpace (Point B.X)
  slices : Nonempty (Slices A.M B.M)

variable {f g}
theorem product_span (h:Product f g) : (f.betti 1).range⊔(g.betti 1).range=⊤ := by
  have := h.fst
  have := h.snd
  let e := h.homeo.homeomorph (prod f g)
  let p : pair P.M⟶pair (A.M×ˢB.M) := move ⟨e,e.continuous⟩ (fun _ b => h.marks.subset b)
  let q : pair (A.M×ˢB.M)⟶pair P.M := move ⟨e.symm,e.symm.continuous⟩ (by
    intro x t
    apply h.marks.symm.subset
    change e (e.symm x)∈A.M×ˢB.M
    rwa [e.apply_symm_apply])
  have a : p≫q=𝟙 _ := by
    apply Cycles.Transport.pair_ext
    ext x
    exact e.symm_apply_apply x
  have b : p≫px A.M B.M=DeligneMarked.arrow f.hom f.marked := by
    apply Cycles.Transport.pair_ext;ext x;rfl
  have c : p≫py A.M B.M=DeligneMarked.arrow g.hom g.marked := by
    apply Cycles.Transport.pair_ext;ext x;rfl
  apply top_unique
  intro v _
  let z := pull 1 q v
  let C := h.slices.some
  have w := congrArg (pull 1 p) (splits C z)
  have r : pull 1 p z=v := by
    rw [show pull 1 p z=pull 1 (p≫q) v from LinearMap.congr_fun (DeligneExceptional.pull_comp ..).symm v,a]
    simp [pull]
  rw [map_add,r] at w
  refine Submodule.mem_sup.mpr ⟨_,⟨pull 1 (across C) z,?_⟩,_,⟨pull 1 (upward C) z,?_⟩,w⟩
  · rw [Site.Map.betti,←b,DeligneExceptional.pull_comp];rfl
  rw [Site.Map.betti,←c,DeligneExceptional.pull_comp];rfl


end SharpPeriods.CurveProducts
