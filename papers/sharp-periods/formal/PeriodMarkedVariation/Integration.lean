module

public import PeriodMarkedVariation.Intrinsic
public import PeriodDeligneLineBase

@[expose] public section

/-!
# The actual marked-line Betti and de Rham frames agree by integration
-/

noncomputable section

namespace SharpPeriods.MarkedVariation

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]


variable (x : Pt B)
open MarkedLine (Index)

abbrev frame : Module.Basis (Index n m) ℂ (V M x) :=
  (MarkedLine.basis ((model M).distinct x)).map (read M x)

abbrev coordinates := (MarkedLattice.betti (model M) x).trans (read M x)

abbrev cycles : ((DeligneLine.D M).bundle.fiber (atPt x)).Betti 1 ≃ₗ[ℂ]
    (pair M).cycles x :=
  (DeligneLineBase.betti M (atPt x) 1).trans
    ((Cycles.Transport.singular 1).mapIso ((comparison M).pair x)).toLinearEquiv.symm

theorem pairing (i : Index n m) (z : ((DeligneLine.D M).bundle.fiber (atPt x)).Betti 1) :
    frame M x i (cycles M x z)=DeligneLinePeriods.forms (fiber M x) i (DeligneLineBase.betti M (atPt x) 1 z) := by
  rw [frame,Module.Basis.map_apply,MarkedLine.basis_apply]
  let e := ((Cycles.Transport.singular 1).mapIso ((comparison M).pair x)).toLinearEquiv
  change (MarkedLine.forms ((model M).distinct x) i) (e (e.symm _))=_
  exact congrArg (MarkedLine.forms ((model M).distinct x) i)
    (e.apply_symm_apply (DeligneLineBase.betti M (atPt x) 1 z))

theorem period [Algebra.FiniteType ℂ B] (E : (DeligneLine.D M).Presentation)
    (v : DeligneLine.V B m n) (z : ((DeligneLine.D M).bundle.fiber (atPt x)).Betti 1) :
    AlgebraicBundlePeriod.period _ E (atPt x) 1 (DeligneLine.entry M v) z=
      ((frame M x).equivFun.symm (atPt x ∘ v)) (cycles M x z) := by
  rw [DeligneLineBase.period,Module.Basis.equivFun_symm_apply]
  let ev : V M x →ₗ[ℂ] ℂ := Module.Dual.eval ℂ _ (cycles M x z)
  change _=ev (∑ i,atPt x (v i) • frame M x i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  exact congrArg (atPt x (v i)*·) (pairing M x i z).symm


end SharpPeriods.MarkedVariation
