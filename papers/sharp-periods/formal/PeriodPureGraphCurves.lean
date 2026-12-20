module

public import PeriodPureGraphCurves.Degrees

@[expose] public section

/-! # Admissibility in every degree for the product minus moving sections -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphCurves
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open ProjectiveMotion (ambient base target product graph closedSet Distinct)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
open scoped Schemes
variable {S X:Space}{n:ℕ}{b:Fin n→(S⟶X)}
variable {Y:Space}

variable [Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
variable (v:Distinct b)

namespace Open
variable (D:Open b Y)
theorem empty (s:Point S)(k:ℕ):DeligneRelativeCup.marks (D.pair v k) s=∅:=(D.model v).noMarks s
theorem finiteMarks (k:ℕ)(s:Point S):(DeligneRelativeCup.marks (D.pair v k) s).Finite:=by
  rw [D.empty v]
  exact finite_empty

abbrev variation (k:ℕ):=system (D.pair v k) (D.model v).model (D.finiteMarks v k)
theorem all (k:ℕ):Result (D.pair v k) (D.variation v k):=by
  refine result _ _ _ fun r=>?_
  change k=1 at r
  subst k
  exact (D.theorem_one v).logarithmic

def Conclusion:=D.G.Trivializes ∧ PureOpenVariation.Result (D.model v) (iso v) ∧
  ∀k,Result (D.pair v k) (D.variation v k)

theorem result:D.Conclusion v:=⟨D.trivial v,D.theorem_one v,D.all v⟩
end Open

theorem graphs:(complement b).Conclusion v:=(complement b).result v

structure Claims :Prop where
  curves:∀{S X:Space}[Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X]
    [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]{n:ℕ}
    (b:Fin n→(S⟶X))(v:Distinct b),
    (complement b).Conclusion v ∧∀{Y:Space}(D:Open b Y),D.Conclusion v

theorem verified :Claims where
  curves _ v:=⟨graphs v,fun D=>D.result v⟩

end SharpPeriods.PureGraphCurves
