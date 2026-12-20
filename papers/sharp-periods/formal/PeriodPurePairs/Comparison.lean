module

public import PeriodPureInclusions
public import PeriodPureExcised

@[expose] public section

/-! # The flat relative comparison from compact to punctured moving pairs -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PurePairs
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

open PureUnordered (Ready)
open PureGraphDescent (Models Absolute)
open Cycles.Transport (pair pair_ext)
open RelativeBetti (family)
open PureGraphCurves (Open motion missing)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
variable {X Y Z:Space} {n m:ℕ} (b:Fin n→(S⟶X))(c:Fin m→(S⟶X))
variable {b} (D:Open b Y)(i:Z⟶Y)
variable [Smooth S.hom][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
open PureInclusions (Distinct Incidence marked boundary marks_graph)
variable (v:Distinct b c)(t:Incidence c D i)
variable [CompactSpace S.left][IsClosedImmersion i.left]

open PureGraphCurves (labels compactPair)
open ProjectiveMotion (base inclusion model)
attribute [local instance] PureIntrinsic.points CompactHodge.hausdorff

omit [Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
include v in
theorem rightLabel:ProjectiveMotion.Distinct c:=fun s i j h=>Sum.inr.inj (v s (a₁:=.inr i) (a₂:=.inr j) h)
omit [Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
include v in
theorem leftLabel:ProjectiveMotion.Distinct b:=fun s i j h=>Sum.inl.inj (v s (a₁:=.inl i) (a₂:=.inl j) h)

local notation "R" => rightLabel c v
local notation "P" => compactPair R
local notation "Q" => marked c D v 1
local notation "H" => model c R _ (ProjectiveMotion.union c)
local notation "C" => ProjectiveMotion.M (base S X) (inclusion c) H 1
local notation "A" => PureFamilies.Complement.model (Open.model (leftLabel c v) D)

def includePair:BoundaryPinching.Arrow (Q).space (P).space where
  f _ z:=⟨along D.i z.val,(Category.assoc z.val D.i (base S X)).trans z.prop⟩
  continuous_total:=((continuous_fst.comp continuous_subtype_val).prodMk
    ((Schemes.continuous_along D.i).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  maps _ _ a:=(Schemes.pull_range D.i (inclusion c)).le a
def flat:BoundaryProjection.Map P Q where
  cycle s:=(includePair c D v).push 1 s
  along γ _ _ h:=(includePair c D v).travels γ 1 h

abbrev fibers:=(D.model (leftLabel c v)).model
abbrev curves:Models Q:=⟨fibers c D v,fun s=>PureInclusions.finite c D _ v (marks_graph c D) s 1⟩
abbrev target (s:Point S):=(labels R).marked s
theorem maps (s:Point S):MapsTo (along (D.fiberMap s)) (marks Q s) (target c v s):=by
  have a:target c v s=missing c s:=by rw [missing,zone,image_univ];rfl
  rw [a,show marks Q s=along (D.fiberMap s) ⁻¹' missing c s from PureInclusions.above c D _ v _ s 1]
  exact mapsTo_preimage _ _

end SharpPeriods.PurePairs
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PurePairs
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

open PureUnordered (Ready)
open PureGraphDescent (Models Absolute)
open Cycles.Transport (pair pair_ext)
open RelativeBetti (family)
open PureGraphCurves (Open motion missing)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
variable {X Y Z:Space} {n m:ℕ} (b:Fin n→(S⟶X))(c:Fin m→(S⟶X))
variable {b} (D:Open b Y)(i:Z⟶Y)
variable [Smooth S.hom][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
open PureInclusions (Distinct Incidence marked boundary marks_graph)
variable (v:Distinct b c)(t:Incidence c D i)
variable [CompactSpace S.left][IsClosedImmersion i.left]

open PureGraphCurves (labels compactPair)
open ProjectiveMotion (base inclusion model)
attribute [local instance] PureIntrinsic.points CompactHodge.hausdorff

local notation "R" => rightLabel c v
local notation "P" => compactPair R
local notation "Q" => marked c D v 1
local notation "H" => model c R _ (ProjectiveMotion.union c)
local notation "C" => ProjectiveMotion.M (base S X) (inclusion c) H 1
local notation "A" => fibers c D v
local notation "N" => curves c D v
variable (s:Point S)
abbrev carrier:=ProjectiveMotion.equiv (base S X) (inclusion c) H 1 s
abbrev value:=RelativeBetti.pull 1 (arrow (D.fiberMap s) (maps c D v s))

theorem factor:(includePair c D v).pair s≫(GraphProduct.iso (base S X) (inclusion c) H s).hom=
    arrow (D.fiberMap s) (maps c D v s):=by
  apply pair_ext
  ext y
  let q:=Schemes.fiberHomeo (base S X) s
  let t: (P).space.bundle.space s:=(includePair c D v).f s (Schemes.fiberHomeo D.p s y)
  change ((ProjectiveMotion.product S X) (q (q.symm t)).val).2=along (D.fiberMap s) y
  erw [q.apply_symm_apply]
  exact congrArg Prod.snd (D.appears s y)

theorem computes (w): (flat c D v).field s (carrier c v s w)=value c D v s w:=by
  ext x
  unfold value
  rw [←factor]
  change _=w (((Cycles.Transport.singular 1).map ((includePair c D v).pair s≫(GraphProduct.iso (base S X) (inclusion c) H s).hom)).hom x)
  erw [Functor.map_comp]
  rfl

end SharpPeriods.PurePairs
