module

public import PeriodPureComplement.Finiteness

@[expose] public section

/-! # Pullback on Betti cohomology through the homeomorphism -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureComplement
open PureCharts (SpaceOf)
open Schemes
open scoped Schemes
variable {X:Space} [LocallyOfFiniteType X.hom] (M:Finset (Point X))

open Cycles.Chains Cycles.Transport PureCup PureDisk PureLocal PureGerms
variable {U T:TopCat.{0}} (e:U≃ₜT)

theorem undo (n:ℕ)(u:V T n):map (X:=U) (Y:=T) e.symm n (map (X:=T) (Y:=U) e n u)=u:=by
  obtain ⟨f,h⟩:=exists_rep u
  have k:=read (X:=U) (Y:=T) e.symm (read (X:=T) (Y:=U) e h)
  have w:pull (X:=U) (Y:=T) e.symm (pull (X:=T) (Y:=U) e f)=f:=by
    funext σ
    change f ((e:C(U,T)).comp ((e.symm:C(T,U)).comp σ))=f σ
    congr 1
    ext t
    exact e.apply_symm_apply _
  rw [w] at k
  exact PureCup.unique k h

def bettiEquiv (n:ℕ):V T n ≃ₗ[ℂ] V U n where
  __:=map (X:=T) (Y:=U) e n
  invFun:=map (X:=U) (Y:=T) e.symm n
  left_inv:=undo e n
  right_inv:=undo e.symm n

theorem integral (n:ℕ)(u:V T n):
    bettiEquiv e n u∈RelativeBetti.lattice (P U) n↔u∈RelativeBetti.lattice (P T) n:=by
  refine ⟨fun k=>?_, PureGerms.integral (X:=T) (Y:=U) e⟩
  rw [←undo e n u]
  exact PureGerms.integral (X:=U) (Y:=T) e.symm k

abbrev transfer (n:ℕ):=bettiEquiv (U:=SpaceOf (scheme M)) (T:=PureMarks.Space (X:=SpaceOf X) M) (points M) n

end SharpPeriods.PureComplement
