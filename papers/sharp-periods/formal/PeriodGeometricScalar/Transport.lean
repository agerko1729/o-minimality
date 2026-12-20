module

public import PeriodGeometricScalar.Graphs

@[expose] public section

/-!
# Every initial Betti class extends to a flat family over a cell
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

open Boxes
variable {S : Schemes.Space} {j : ℕ}
variable [Smooth S.hom] {P : Pair S} (D : Image P) (W : Window S j)
  (a : Op.sections W.U D.M) (f : RealSpace (j+j) → ℂ) (R : Selection)

include D in
theorem initial_class {k : ℕ} (U : Locus.Domain S k) [SimplyConnectedSpace U] (x : U) (b : P.cycles x.val.2) :
    ∃ w : ∀ z : U, P.cycles z.val.2, Flat P U w ∧ w x = b := by
  let τ (z : U) : Path.Homotopic.Quotient x z := .mk (PathConnectedSpace.somePath x z)
  have sub (z : U) : Subsingleton (Path.Homotopic.Quotient x z) :=
    ((simply_connected_iff_paths_homotopic.mp inferInstance).2 x z)
  let w (z : U) := (D.dual z.val.2).symm (Locus.carry U D.F (τ z) (D.dual x.val.2 b))
  refine ⟨w,fun y z γ => (D.travel_iff ..).mpr ?_,?_⟩
  · have h : τ z = (τ y).trans (.mk γ) := (sub z).elim _ _
    change D.dual z.val.2 (w z) = Locus.carry U D.F (.mk γ) (D.dual y.val.2 (w y))
    simp only [w,LinearEquiv.apply_symm_apply,h,Locus.carry_trans,LinearEquiv.trans_apply]
  · have h : τ x = .refl x := (sub x).elim _ _
    have e : Locus.carry U D.F (τ x) = LinearEquiv.refl ℂ _ := by
      rw [h]
      exact parallel_refl D.F
    simp only [w,e,LinearEquiv.refl_apply,LinearEquiv.symm_apply_apply]

include D in
theorem extend (h : IsCell W.Y) (x : W.locus) (b : P.cycles x.val.2) :
    ∃ w : ∀ z : W.locus, P.cycles z.val.2, Flat P W.locus w ∧ w x = b := by
  have := cell_contractible h
  have := W.homeo.symm.contractibleSpace
  exact initial_class D W.locus x b

variable (b : ∀ z : W.locus, P.cycles z.val.2)

def evaluated (z : RealSpace (j+j)) :=
  if h : z ∈ W.Y then D.period a (W.point ⟨z,h⟩) (b (W.inc ⟨z,h⟩)) else 0

theorem evaluation (z : W.locus) : D.period a z.val.2 (b z) = evaluated D W a b z.val.1 := by
  obtain ⟨x,rfl⟩ := W.homeo.surjective z
  change D.period a (W.point x) (b (W.inc x)) = evaluated D W a b x.val
  rw [evaluated,dite_eq_left x.prop]

end SharpPeriods.GeometricScalar
