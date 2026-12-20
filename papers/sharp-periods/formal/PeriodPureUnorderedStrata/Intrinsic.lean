module

public import PeriodPureUnorderedStrata.Removal

@[expose] public section

/-! # Agreement with canonical cohomology on all fibers of the open family -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureUnorderedStrata
open Schemes (Space Point along pull pr₁ pr₂ pullMap affine specMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product condition)
open IsotrivialCurves (square)
open PureUnordered (Split Constant Ready Omits)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

theorem void {A B:Type}[TopologicalSpace A][TopologicalSpace B][IsEmpty B]
    (G:RelativeBetti.Family A B):G.Trivializes:=by
  have:IsEmpty (G.bundle.total univ):=⟨fun x=>isEmptyElim x.val.2⟩
  let q:Cycles.Transport.Product G.bundle univ:=
    {Model:=B,relative:=∅,iso:=fun _ _=>Homeomorph.empty,
     preserves:=fun _ _ x=>isEmptyElim x,
     projection:=⟨isEmptyElim,continuous_of_discreteTopology⟩,inverse:=fun _ _ x=>isEmptyElim x}
  exact fun _=>⟨univ,q,Filter.univ_mem,continuous_of_discreteTopology⟩

variable [Smooth S.hom](P:Pair S)
theorem empty (u:IsEmpty (Point P.X))(x:Point S):Subsingleton (MixedComparison.V P x):=by
  have t:DeligneRelativeCup.marks P x=univ:=eq_univ_of_forall fun y=>
    (u.false (along (Schemes.inclusion P.p x) y)).elim
  exact PurePunctured.Compactification.whole t _

theorem null (u:IsEmpty (Point P.X))(M:DeligneStrata.Structure P):PureGraphCurves.Result P M:=by
  have h:= (DeligneCurveVariationRange.trivialSystem M (empty P u) P.degree (PureGraphDescent.width P.degree)).2
  refine ⟨?_,(SaitoPolarizations.reads (DeligneSubquotient.realizes h)).1,h,fun _ _=>SaitoPolarizations.verified.boundary h⟩
  intro x D _
  have r:=PurePairLattice.pathConnected D
  obtain ⟨y⟩:=r.nonempty
  exact (u.false (along (Schemes.inclusion P.p x) y)).elim

end SharpPeriods.PureUnorderedStrata
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureUnorderedStrata
open Schemes (Space Point along pull pr₁ pr₂ pullMap affine specMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product condition)
open IsotrivialCurves (square)
open PureUnordered (Split Constant Ready Omits)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

open GeometricStrata RelativeBetti.Geometric
open DeligneMarkedModel (restrict)
open DeligneMultipleMarks (Reduced simultaneous)
open DeligneMarkDichotomy (Dichotomy Full)
open DeligneIntrinsicFamilies (Proper)
open DeligneFamilyMap (Family)
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open PurePunctured (Compactification)
open DeligneCurveBase (Curves structureOn)
variable [LocallyOfFiniteType U.hom][CompactSpace U.left][IsSeparated U.hom]

theorem agrees {M:DeligneMarked.Mark U}(D:Compactification U)
    (u:DeligneCurveDimension.Curves U)(w:DeligneClosedSupports.Algebraic M)
    (m:M.Finite)(k:ℕ):DeligneCurves.mixed u w k=D.mixed m k:=by
  have:=D.domain
  have:=D.regular
  let h:=DeligneDimensionOne.smooth U
  rw [DeligneCurves.integral u w h,(DeligneIntegralCurves.intrinsic h _ k).smooth D,
    Compactification.relative,dite_eq_left m]

variable (B:Family K)[Curves B][IsSeparated B.p.left]
  (V:Site (affine K))[Algebra.IsStandardSmooth ℂ V.R][Smooth V.space.hom]
  (h:B.supports V.support)(k:ℕ)
abbrev M:=structureOn B V.enter h k
theorem intrinsic:PureGraphCurves.Canonical _ (M B V h k):=by
  intro x D w
  refine (DeligneCurveBase.computes B V.enter h k x).trans ?_
  have:IsSeparated (Schemes.fiber (pr₂ B.p V.enter) x).hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd (restrict B V.enter).p.left x.left))
  have:LocallyOfFiniteType (Schemes.fiber (pr₂ B.p V.enter) x).hom:=
    RelativeBetti.IntegralChains.of_closed (Schemes.inclusion (restrict B V.enter).p x)
  have:CompactSpace (Schemes.fiber (pr₂ B.p V.enter) x).left:=
    RelativeBetti.IntegralChains.compact (Schemes.inclusion (restrict B V.enter).p x)
  exact agrees (U:=Schemes.fiber (pr₂ B.p V.enter) x) D _ _ w k

end SharpPeriods.PureUnorderedStrata
