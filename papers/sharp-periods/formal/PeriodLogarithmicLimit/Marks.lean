module

public import PeriodLogarithmicLimit.Generic
public import PeriodMarkedLimit

@[expose] public section

/-!
# The shifted frame of a marked line
-/

noncomputable section

namespace SharpPeriods.LogarithmicLimit

namespace Marked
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
open MarkedAdmissibility (basis)



variable (x : Pt B) (L : MarkedMotion.ArrayLog n m)
def family := ((model M).frame x L).map (MarkedScheme.read M x)
def part (s : Set (Fin m ⊕ Fin n)) := Submodule.span ℂ (shifted (basis M) x L '' s)

theorem shifted_eq : shifted (basis M) x L=family M x L := by
  funext i
  rw [family,Module.Basis.map_apply]
  cases i with
  | inl j =>
    rw [MarkedMotion.Family.frame_left]
    exact MarkedAdmissibility.left M x j
  | inr i =>
    rw [MarkedMotion.Family.frame_right,MarkedMotion.shift,map_sub,map_sum]
    change frame M x (.inr i)-∑ k,L i k • frame M x (.inl k)=_
    simp only [map_smul,MarkedAdmissibility.left,MarkedAdmissibility.right]

theorem right : part M x L (range Sum.inr)=MarkedVariation.graph M x L := by
  rw [part,shifted_eq,← range_comp,MarkedVariation.graph,MarkedWeights.graph,Submodule.map_span,← range_comp]
  rfl

theorem left : part M x L (range Sum.inl)=bottom M x := by
  rw [part,← range_comp,MarkedAdmissibility.bottom_eq,LogarithmicRows.Frame.sub,← range_comp]
  rfl

@[simp] theorem univ : part M x L Set.univ=⊤ := by rw [part,shifted_eq,image_univ,Module.Basis.span_eq]
@[simp] theorem empty : part M x L ∅=⊥ := by rw [part,image_empty,Submodule.span_empty]

end Marked

end SharpPeriods.LogarithmicLimit
