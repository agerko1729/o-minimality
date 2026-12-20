module

public import PeriodPurePunctured.Period

@[expose] public section

/-! # Algebraic realization of the relative logarithmic Hodge filtration -/

noncomputable section
open CategoryTheory AlgebraicGeometry Function Set
open scoped Classical Topology
namespace SharpPeriods.PurePunctured
open Schemes
open PureCharts (SpaceOf Algebraic)
open DeligneMarked (Mark)
open DeligneGeometry
open scoped Schemes
variable {X U:Space}

namespace Compactification
variable (D:Compactification U) {M:Mark U} (m:M.Finite)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient

open PureThirdKind PureLogarithm
variable (E:Presentation D.X)(u:PureRelative.V M)
abbrev residue:PureTangent.Values D.X:=coefficients D.Z (D.circles.periods (D.q M u))
def Represents (v:PureTangent.Values D.X):=
  ∃b,AlgebraicForm D.atlas D.algebraic E.D b ∧ LogForm D.atlas D.Z b v ∧
    ∃f:PureCup.Raw (SpaceOf D.X) 1,PureRelative.Reads (M:=D.Z) M D.points f u∧Integral D.atlas D.Z b f

theorem periods (v:PureTangent.Values D.X):
    D.Represents E u v ↔ u∈(D.degreeOne m).F 1 ∧ v=D.residue u:=by
  have e:=PureAnalytic.logarithmic D.atlas D.algebraic E D.Z D.circles (D.q M u) v
  change D.Represents E u v ↔ u∈D.flag M ∧ v=D.residue u
  constructor
  · rintro ⟨b,j,h,f,t,q⟩
    exact ⟨⟨f,t,characterization.mpr ⟨b,v,q,h⟩⟩,(e.mp ⟨b,j,h,f,PureRelative.Reads.lower t,q⟩).2⟩
  rintro ⟨⟨g,t,r⟩,w⟩
  have p:=PureRelative.Reads.lower t
  obtain ⟨b,j,h,f,k,l⟩:=e.mpr ⟨⟨g,p,r⟩,w⟩
  have y:=PureUniqueness.uniqueness k p (characterization.mpr ⟨b,v,l,h⟩) r
  have c:PureRelative.take (M:=D.Z) (Y:=SpaceOf U) D.points f=
      PureRelative.take (M:=D.Z) (Y:=SpaceOf U) D.points g:=
    congrArg (PureLocal.pull (X:=D.openSpace) (Y:=SpaceOf U) D.points) y
  exact ⟨b,j,h,f,show DeligneRelativeCup.Reads _ u from c.symm ▸ t,l⟩

end Compactification
end SharpPeriods.PurePunctured
end

noncomputable section
open CategoryTheory AlgebraicGeometry Function Set
open scoped Classical Topology
namespace SharpPeriods.PurePunctured
open Schemes
open PureCharts (SpaceOf Algebraic)
open DeligneMarked (Mark)
open DeligneGeometry
open scoped Schemes
variable {X U:Space}

structure Claims :Prop where
  marked : ∀{U:Space}(D:Compactification U){M:Mark U}(m:M.Finite),D.conclusion m
  algebraic : ∀{U:Space}(D:Compactification U){M:Mark U}(m:M.Finite)
    (E:PureThirdKind.Presentation D.X)(u:PureRelative.V M)(v:PureTangent.Values D.X),
    D.Represents E u v ↔ u∈(D.degreeOne m).F 1 ∧ v=D.residue u
  maps : ∀{U V:Space}(D:Compactification U){M:Mark U}(m:M.Finite)
    (E:Compactification V){N:Mark V}(n:N.Finite)(f:U⟶V)(s:MapsTo (along f) M N)(g:D.X⟶E.X),
    D.i ≫ g = f ≫ E.i → (E.degreeOne n).Maps (D.degreeOne m) (RelativeBetti.pull 1 (DeligneMarked.arrow f s))
  compactifications : ∀{U:Space}(D E:Compactification U){M:Mark U}(m:M.Finite)(g:D.X⟶E.X),
    D.i ≫ g=E.i → E.degreeOne m=D.degreeOne m

theorem verified:Claims where
  marked:=@Compactification.result
  algebraic:=@Compactification.periods
  maps _ _ m _ _ n f s g w:=Compactification.maps _ m _ n f s g w
  compactifications D E _ m g w:=D.independent m E g w

end SharpPeriods.PurePunctured
