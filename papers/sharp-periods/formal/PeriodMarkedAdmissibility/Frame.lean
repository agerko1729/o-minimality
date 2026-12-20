module

public import PeriodMarkedVariation
public import PeriodLogarithmicFlags.Theorem

@[expose] public section

/-!
# The integrated frame on the scheme satisfies the logarithmic transport law
-/

noncomputable section

namespace SharpPeriods.MarkedAdmissibility

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]
open AlgebraicBundle (Op)
open MarkedVariation (frame system G a)
open RelativeBetti.Monodromy (forms)


omit [Smooth (affine B).hom] in
def ratios (i : Fin n) (j : Fin m) : LogarithmicRows.UnitOn (affine B) where
  f := (model M).ratio i j
  regular U := by
    let t : B →ₐ[ℂ] Op.ring U := Schemes.algebraMapOf (Op.chart U).enter
    refine ⟨Units.map t.toMonoidHom (M.ratio i j),fun y => ?_⟩
    rw [MarkedScheme.ratio]
    have e : atPt (Op.point U y)=y.comp t := by
      apply Schemes.spec_inj
      rw [Schemes.spec_recover,Schemes.spec_comp,show specMap t=(Op.chart U).enter from Schemes.spec_recover _]
      rfl
    rw [e]
    rfl

@[simp] theorem left (x : Pt B) (j : Fin m) : frame M x (.inl j)=read M x (MarkedLine.eta ((model M).distinct x) j) := by
  rw [frame,Module.Basis.map_apply,MarkedLine.basis_apply]
  rfl

@[simp] theorem right (x : Pt B) (i : Fin n) : frame M x (.inr i)=read M x (MarkedLine.omega ((model M).distinct x) i) := by
  rw [frame,Module.Basis.map_apply,MarkedLine.basis_apply]
  rfl

def basis : LogarithmicRows.Frame (pair M) m n where
  b := frame M
  u := ratios M
  left γ j := by rw [left,natural,((model M).result γ).marked,left]
  right γ i := by
    rw [right,natural,(model M).transport,map_sub,right]
    simp only [MarkedMotion.shift,map_sum,map_smul,left]
    rfl


end SharpPeriods.MarkedAdmissibility
