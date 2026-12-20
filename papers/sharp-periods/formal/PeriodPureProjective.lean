module

public import PeriodPureProjective.Space
public import PeriodPureTransfer

@[expose] public section

/-! # Canonical Hodge structures of complex projective spaces and isomorphic scheme fibers. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProjective
open Schemes Koszul SmoothProj
variable {m : ℕ}

open PureFibers
attribute [local instance] PureFibers.smooth PureFibers.compact joint_smooth joint_mono PureAtlas.smooth

variable {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left]

structure Fiber (m : ℕ) : Prop where
  hodge : PureFibers.Conclusion P x
  rank : Module.finrank ℂ (P.space.V P.degree x) = number m P.degree
  steps : ∀j,geometric P x j = if 2*j ≤ (P.degree:ℤ) then ⊤ else ⊥

theorem fibers (e : scheme m ≅ pull P.p x) : Fiber P x m := by
  have h := compute (pr₂ P.p x) (pullMap P.p x P.i) (isomorphic e)
  let E := moveFiber P.p P.i x P.degree
  have r := h.hodge.2 P.degree
  refine ⟨PureTransfer.pure P x h.hodge.1 r.2.1,E.finrank_eq.symm.trans (h.betti P.degree),fun j => ?_⟩
  change (canonical (pr₂ P.p x) (pullMap P.p x P.i) P.degree j).map E.toLinearMap = _
  rw [r.1 j]
  split
  · exact (Submodule.map_top E.toLinearMap).trans (LinearMap.range_eq_top.mpr E.surjective)
  exact Submodule.map_bot _

structure Claims : Prop where
  smooth : ∀d,Smooth (morphism (d+1)).left
  proper : ∀d,IsProper (morphism (d+1)).left
  space : ∀d,Result (morphism (d+1)) (PureAtlas.mark (scheme (d+1))) (d+1)
  fiber : ∀{B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left]
    (d : ℕ),Nonempty (scheme (d+1) ≅ pull P.p x) → Fiber P x (d+1)

theorem verified : Claims where
  smooth d := PureProjective.smooth (d+1)
  proper d := proper (d+1)
  space := projective
  fiber P x _ _ _ _ _ e := fibers P x e.some
end SharpPeriods.PureProjective
