module

public import PeriodPureLocalCurves.Multisection

@[expose] public section

/-! # Proper étale trivializations over dense opens of simultaneous curve families -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureLocalCurves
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
open DeligneCurveBase (Curves structureOn)
open PureGraphDescent (Models Absolute)
open PureGraphCurves (Result)
open DeligneArrows (replace enlarge)
open PureUnorderedStrata (M)
open Schemes (principal)
open IsotrivialCurves (Local)

theorem tower (f:T⟶S)(g:U⟶T)(d:Split (pr₂ (pr₂ p f) g)):Split (pr₂ p (g≫f)):=by
  obtain ⟨Y,w,_,_,a,X,b,c,t,⟨e⟩⟩:=d
  let D:=((square p f).paste (square (pr₂ p f) g)).paste (square (pr₂ (pr₂ p f) g) w)
  let E:=(square p (g≫f)).paste (square (pr₂ p (g≫f)) w)
  exact ⟨Y,w,inferInstance,inferInstance,a,X,b,c,t,⟨D.reindex E (𝟙 Y) (Category.id_comp _) e⟩⟩

theorem split [IsDomain K](q:L⟶affine K)(d:Local q):
    ∃r:K,r≠0 ∧∀b:K,r∣b→b≠0→Split (pr₂ q (principal b)):=by
  obtain ⟨U,f,_,_,z,X,s,t,l,⟨e⟩⟩:=d (origin (K:=K))
  obtain ⟨r,hr,v⟩:=multisection f z
  refine ⟨r,hr,fun b h w=>?_⟩
  obtain ⟨T,g,_,_,a,k,p⟩:=v b h w
  let A:=(square q (principal b)).paste (square (pr₂ q (principal b)) g)
  exact ⟨T,g,inferInstance,inferInstance,a,X,s,t,l,⟨(square q f).reindex A k p e⟩⟩

variable (A:Family K)(d:Local A.p)
include d
theorem proper:Proper A:=by
  have q:=d.curves
  intro x
  have:=(q x).1
  exact ⟨PureIntrinsic.proper (A.top x),(q x).2⟩

omit [Algebra.FiniteType ℂ K] in
theorem site (V:Site (affine K)):∃r:V.R,r≠0 ∧ ∀ (b:V.R) (e:b≠0), r ∣ b → Split (pr₂ A.p (V.shrink b e).enter):=by
  obtain ⟨r,s,t⟩:=split _ (d.pull V.enter)
  exact ⟨r,s,fun b e y=>tower V.enter (principal b) (t b y e)⟩

end SharpPeriods.PureLocalCurves
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureLocalCurves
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
open DeligneCurveBase (Curves structureOn)
open PureGraphDescent (Models Absolute)
open PureGraphCurves (Result)
open DeligneArrows (replace enlarge)
open PureUnorderedStrata (M)
open Schemes (principal)
open IsotrivialCurves (Local)
variable {J:Type} [Finite J] (B:J→Family K)

def Regular (P:Piece (affine K)):=∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom),
  @Site.piece _ V hs=P ∧∀j,Reduced (B j) V ∧Split (pr₂ (B j).p V.enter)

variable [∀j,IsSeparated (B j).p.left] [∀j,SmoothOfRelativeDimension 1 (B j).p.left]
theorem generic (h:∀j,Local (B j).p) {H:Set (affine K).left→Prop}:Generic (Regular B) H:=by
  intro Q _
  have p j:=proper (B j) (h j)
  obtain ⟨r,hr,a⟩:=simultaneous (P:=fun j b d => Dichotomy (restrict (B j) (Q.shrink b d).enter))
    (fun j => DeligneMarkDichotomy.generic (B j) (p j) Q)
  let T:=Q.shrink r hr
  obtain ⟨f,hf,t⟩:=simultaneous (P:=fun j b d => Reduced (B j) (T.shrink b d))
    (fun j => DeligneMultipleMarks.reduce (B j) (p j) T (a r hr dvd_rfl j))
  obtain ⟨g,hg,w⟩:=SpecializationStrata.generic_smooth T.R
  obtain ⟨m',hm,q⟩:=simultaneous (P:=fun j b d => Split (pr₂ (B j).p (T.shrink b d).enter))
    (fun j => site (B j) (h j) T)
  let b:=g*(f*m')
  have d:b≠0:=mul_ne_zero hg (mul_ne_zero hf hm)
  have m:Algebra.IsStandardSmooth ℂ (Schemes.Away b):=SmoothProj.Pair.Good.product w (f*m')
  have s:Smooth (affine (Schemes.Away b)).hom:=GeometricDirect.affine_smooth
  let Z:=T.shrink b d
  obtain ⟨U,hU,k⟩:=T.shrink_open b d
  obtain ⟨V,hV,l⟩:=Q.shrink_open r hr
  have y:f*m'∣b:=dvd_mul_left ..
  have x j:=And.intro (t b d ((dvd_mul_right _ _).trans y) j) (q b d ((dvd_mul_left _ _).trans y) j)
  exact ⟨@Site.piece _ Z s,⟨Z,m,s,rfl,x⟩,U∩V,hU.inter hV,
    k.trans ((congrArg (U∩·) l).trans (inter_assoc ..).symm)⟩

theorem regular (h:∀j,Local (B j).p){H:Set (affine K).left→Prop}(q:Selectable H):
    ∃D:Partition (affine K) univ,∀U∈D.pieces,Regular B U ∧H U.support:=(generic B h).all q

end SharpPeriods.PureLocalCurves
