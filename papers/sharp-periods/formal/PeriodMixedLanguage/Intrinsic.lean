module

public import PeriodGeometricProducts
public import PeriodAlgebraicBundleIntrinsic

@[expose] public section

/-!
# Single scalar continuation for intrinsic de Rham sections
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedLanguage

open AlgebraicBundle GeometricPeriods GeometricScalar PerversePeriods SharpLN.LN SharpLN.Filtration Converse
open LocalPeriods.LocalClass (Section values)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {j : ℕ}

variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (W : Window S j)
  (z : Section P.p P.i P.degree W.U.val) (f : RealSpace (j+j) → ℂ)

/-- Continue the scalar period of a section of the local de Rham cohomology
sheaf. This definition makes no choice of a regular differential module. -/
def Intrinsic := Branch P W.locus (fun _ x c (_ : Fin 1) => values z x c) (fun t _ => f t)

theorem agrees (D : Image P) (s : Op.sections W.U D.M) (h : AlgebraicBundleClasses.Matches D z s) :
    Intrinsic W z f ↔ Single D W s f := by
  constructor
  · intro e x
    obtain ⟨b,hb⟩ := e x
    exact ⟨b,fun y γ c hc => funext fun i =>
      (h _ y.prop.1 c).trans (congrFun (hb y γ c hc) i)⟩
  · intro e x
    obtain ⟨b,hb⟩ := e x
    exact ⟨b,fun y γ c hc => funext fun i =>
      (h _ y.prop.1 c).symm.trans (congrFun (hb y γ c hc) i)⟩

theorem smooth (D : Image P) (h : RegularSingular D.F) [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] :
    (∃ z,Intrinsic (P:=P) W z f) ↔ ∃ s,Single D W s f := by
  let C := AlgebraicBundleClasses.realizes D h
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨C.apply z,(agrees W z f D _ (C.evaluates z)).mp hz⟩
  rintro ⟨s,hs⟩
  obtain ⟨z,rfl⟩ := AlgebraicBundleIntrinsic.surjective D h s
  exact ⟨z,(agrees W z f D _ (C.evaluates z)).mpr hs⟩

end SharpPeriods.MixedLanguage
