module

public import PeriodSmoothCover
public import PeriodHypercover.Extension
public import PeriodHypercover.Stages

@[expose] public section

/-!
# Filling matching schemes by compatible smooth affine maps
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Truncated

variable {N k : ℕ} {D : Truncated N} {hk : k ≤ N} {n : ℕ}


structure Filling (D : Truncated N) (hk : k ≤ N) where
  A : Space
  [affine : IsAffine A.left]
  [smooth : Smooth A.hom]
  edge : D.Boundary hk (k+1) A
  lifts : Lifts edge.realize

attribute [instance] Filling.smooth Filling.affine

def Bounded.fill (h : D.Bounded) (hk : k ≤ N) : D.Filling hk := by
  let B := h.shell hk (k+1)
  let s := (SmoothCover.scheme B.base.obj).some
  refine ⟨s.Y,B.face.comap s.map,?_⟩
  rw [Boundary.comap_realize]
  exact (Lifts.section_ B.homeo.symm B.homeo.symm.continuous B.homeo.apply_symm_apply).comp s.lifts

namespace Filling

variable (G : D.Filling hk) {A : Space} (F : D.Boundary hk (k+1) A)

def join : D.Boundary hk (k+1) (Attach.sum G.A A Unit) where
  get hj u := Attach.out (G.edge.get hj u) (fun _ => F.get hj u)
  agree hi hj u v := by
    apply Attach.ext
    · rw [← Category.assoc,Attach.old_out,Attach.old_out,G.edge.agree hi hj]
    · intro i
      rw [← Category.assoc,Attach.cell_out,Attach.cell_out,F.agree hi hj]

def add [IsAffine A.left] [Smooth A.hom] : D.Filling hk where
  A := Attach.sum G.A A Unit
  edge := G.join F
  lifts := by
    let f := Attach.old G.A A Unit
    have e : G.edge.realize = (G.join F).realize ∘ along f := by
      funext p
      apply Subtype.ext
      funext j u
      change p ≫ G.edge.get _ u = (p ≫ f) ≫ Attach.out _ _
      rw [Category.assoc,show f = Attach.old G.A A Unit from rfl,Attach.old_out]
    exact Lifts.of_comp (e ▸ G.lifts) (continuous_along _)

variable {E : Truncated N} (a : Hom E D) (H : E.Filling hk)

theorem compatible :
    H.edge.Commutes (G.add (H.edge.map a)).edge a (Attach.cell G.A H.A Unit ()) :=
  fun hi u => (Attach.cell_out (G.edge.get hi u) (fun _ : Unit => (H.edge.map a).get hi u) ()).symm

end Filling
end Truncated

end SharpPeriods.Hypercover
