module

public import PeriodGeometricPeriods.Recover
public import PeriodFreeConnection.Compare

@[expose] public section

/-!
# Realization of a horizontal relative period basis
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricPeriods

open scoped Schemes
open AlgebraicBundle HodgeSheaf HodgeComparison FreeConnection

namespace Model

variable {A : Type} [CommRing A] [Algebra ℂ A] [Smooth (Schemes.affine A).hom] {n r : ℕ}
  (P : Pair (Schemes.affine A)) (D : Coframe.Coordinates ℂ A (Fin n))
  (F : FormalConnection.Flat A (Fin r → A))
  (E : ∀ x, P.cycles x ≃ₗ[ℂ] (Fin r → ℂ))

def Basis : Prop := HorizontalRows D F E (P.space.rule P.degree)

variable {P D F E} (h : Basis P D F E)

def Basis.comparison : Comparison P.germs (model D F) :=
  HorizontalRows.comparison h P.system

def Basis.image (d : ℤ := n) : Image P := Image.ofComparison P (model D F) h.comparison d

theorem Basis.pairing (d : ℤ) (x : Schemes.Point (Schemes.affine A)) (b : P.cycles x)
    {O : (Schemes.affine A).left.Opens} (s : Γ(sheaf A r,O)) :
    (h.image d).period s x b = ((identify E x) b).eval s := by
  refine (Image.period_ofComparison P (model D F) h.comparison d s x b).trans ?_
  let C := h.comparison
  have e : C.toDR x (C.sectionClass s x) = sectionValue s x := (C.toDR x).apply_symm_apply _
  exact (primal_eval E x (C.sectionClass s x) b).symm.trans
    (congrArg (fun t : Fibre (sheaf A r) x => t (identify E x b)) e)

theorem Basis.global (d : ℤ) (x : Schemes.Point (Schemes.affine A)) (b : P.cycles x)
    (w : Fin r → A) :
    (h.image d).period (section_ w) x b = value x (E x b) w := by
  rw [h.pairing,section_eval,identify,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem Basis.dual (d : ℤ) (x : Schemes.Point (Schemes.affine A)) (b : P.cycles x) :
    (h.image d).dual x b = identify E x b := by
  apply (row x r).injective
  funext i
  exact ((h.image d).eval (localFrame (full A) r i) x b).trans (h.pairing d x b _)

end Model

end SharpPeriods.GeometricPeriods
