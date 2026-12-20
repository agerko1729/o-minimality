module

public import PeriodPurePunctured.Compactification

@[expose] public section

/-! # The period structure and its strict pullback on marked open curves -/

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

instance finite_open:Module.Finite ℤ (RelativeBetti.HZ (PureCup.P D.openSpace) 1):=
  PureComplement.finite_curve D.Z 1

def atlas:PureDisk.Atlas (SpaceOf D.X):=(PureThirdKind.scheme D.X).2.1.choose
theorem algebraic:Algebraic D.atlas:=(PureThirdKind.scheme D.X).2.1.choose_spec
def circles:PureMarks.System D.atlas D.Z:=(PureMarks.select D.atlas D.Z).some

theorem open_curve:PureOpen.Result D.circles:=PureOpen.open_curve D.algebraic _

include D m in
theorem full (k:ℕ):Hodge.Full (RelativeBetti.lattice (Cycles.Transport.pair M) k):=
  letI:=D.moduleFinite m k
  RelativeBetti.full _ _

def degreeOne:DeligneCanonical.Mixed M 1:=
  letI:=D.discrete m
  PureRelative.structureOne (X:=SpaceOf D.X) (Y:=SpaceOf U) M D.points D.open_curve (D.full m 1)

abbrev conclusion:=
  letI:=D.discrete m
  PureRelative.Result (X:=SpaceOf D.X) (Y:=SpaceOf U) M D.points D.open_curve (D.full m 1)

theorem result:D.conclusion m:=by
  have:=D.discrete m
  exact PureRelative.result (X:=SpaceOf D.X) (Y:=SpaceOf U) M D.points D.open_curve (D.full m 1)

theorem ready:DeligneEffective.Effective (D.degreeOne m):=by
  have:=D.discrete m
  exact (D.result m).ready
theorem polarized:DeligneGradedPolarization.All (D.degreeOne m):=by
  have:=D.discrete m
  exact (D.result m).polarizable

abbrev q (M:Mark U):=PureRelative.projection (X:=SpaceOf D.X) (Y:=SpaceOf U) (M:=D.Z) M D.points
abbrev flag (M:Mark U):=PureRelative.flag (X:=SpaceOf D.X) (Y:=SpaceOf U) D.atlas (M:=D.Z) M D.points

theorem H:(D.degreeOne m).F=PureOpen.one (D.flag M):=rfl
theorem W (j:ℤ):(D.degreeOne m).W j=if j<0 then ⊥ else if j=0 then (DeligneRelativeCup.strip M 1).ker
    else if j=1 then (PureMarks.res (X:=SpaceOf D.X) D.Z).range.comap (D.q M) else ⊤:=by
  have:=D.discrete m
  exact (D.result m).weights _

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

namespace Compactification
variable (D:Compactification U) {M:Mark U} (m:M.Finite)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient

variable {V:Space} (E:Compactification V) {N:Mark V} (n:N.Finite)
    (f:U⟶V)(s:MapsTo (along f) M N) (g:D.X⟶E.X)(u:D.i ≫ g = f ≫ E.i)

include u in
theorem maps:
    (E.degreeOne n).Maps (D.degreeOne m) (RelativeBetti.pull 1 (DeligneMarked.arrow f s)):=by
  have:=D.discrete m
  have:=E.discrete n
  have w:PureRelative.square (X:=SpaceOf D.X) (X':=SpaceOf E.X) (Y:=SpaceOf U) (Y':=SpaceOf V)
      (M:=D.Z) (M':=E.Z) M D.points N E.points (PureRamified.points g) (DeligneMarked.arrow f s):=by
    intro y
    change (y ≫ f) ≫ E.i = (y ≫ D.i) ≫ g
    rw [Category.assoc,Category.assoc,u]
  exact PureRelative.morphism w D.open_curve E.open_curve (D.full m 1) (E.full n 1)
    (PureRamified.morphism g D.algebraic E.algebraic)

theorem independent (E:Compactification U) (g:D.X⟶E.X) (k:D.i ≫ g=E.i):E.degreeOne m=D.degreeOne m:=by
  have s:MapsTo (along (𝟙 U)) M M:=fun x h=>by change x ≫ 𝟙 U∈M;rw [Category.comp_id];exact h
  have a:=maps D m E m (𝟙 U) s g (k.trans (Category.id_comp _).symm)
  rw [DeligneMarked.identity] at a
  have e:RelativeBetti.pull 1 (𝟙 (Cycles.Transport.pair M))=LinearMap.id:=by
    rw [RelativeBetti.pull,CategoryTheory.Functor.map_id];rfl
  rw [e] at a
  exact Mixed.independent a.weight a.hodge

end Compactification
end SharpPeriods.PurePunctured
