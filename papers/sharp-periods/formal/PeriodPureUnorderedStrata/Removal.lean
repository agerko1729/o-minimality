module

public import PeriodPureUnordered
public import PeriodDeligneSmoothCurveVariations

@[expose] public section

/-! # Stratifying a moving closed family of punctures -/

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

theorem split (d:Split p)(g:T⟶S):Split (pr₂ p g):=by
  obtain ⟨Y,f,_,_,a,X,b,c,t,⟨e⟩⟩:=d
  let h:=pr₂ f g
  have:IsProper h.left:=inferInstanceAs (IsProper (Limits.pullback.snd f.left g.left))
  have:Etale h.left:=inferInstanceAs (Etale (Limits.pullback.snd f.left g.left))
  have u:Function.Surjective h.left:=by
    intro x
    obtain ⟨z,v⟩:=a (g.left x)
    obtain ⟨y,_,r⟩:=Scheme.Pullback.exists_preimage_pullback z x v
    exact ⟨y,r⟩
  let A:=(square p g).paste (square (pr₂ p g) h)
  exact ⟨_,h,inferInstance,inferInstance,u,X,b,c,t,⟨(square p f).reindex A (pr₁ f g) (condition f g) e⟩⟩

theorem localModel (d:Split p):IsotrivialCurves.Local p:=by
  obtain ⟨Y,f,_,_,a,w⟩:=d
  exact fun x=>⟨Y,f,inferInstance,inferInstance,a x,w⟩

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
variable {J:Type} [Finite J] (B:J→Family K)

def Regular (P:Piece (affine K)):=∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom),
  @Site.piece _ V hs=P ∧∀j,Reduced (B j) V

variable [∀j,IsSeparated (B j).p.left] [∀j,SmoothOfRelativeDimension 1 (B j).p.left]
theorem generic (p:∀j,Proper (B j)) {H:Set (affine K).left→Prop}:Generic (Regular B) H:=by
  intro Q _
  obtain ⟨r,hr,a⟩:=simultaneous (P:=fun j b d => Dichotomy (restrict (B j) (Q.shrink b d).enter))
    (fun j => DeligneMarkDichotomy.generic (B j) (p j) Q)
  let T:=Q.shrink r hr
  obtain ⟨f,hf,t⟩:=simultaneous (P:=fun j b d => Reduced (B j) (T.shrink b d))
    (fun j => DeligneMultipleMarks.reduce (B j) (p j) T (a r hr dvd_rfl j))
  obtain ⟨g,hg,w⟩:=SpecializationStrata.generic_smooth T.R
  let b:=g*f
  have d:b≠0:=mul_ne_zero hg hf
  have m:Algebra.IsStandardSmooth ℂ (Schemes.Away b):=SmoothProj.Pair.Good.product w f
  have s:Smooth (affine (Schemes.Away b)).hom:=GeometricDirect.affine_smooth
  let Z:=T.shrink b d
  obtain ⟨U,hU,k⟩:=T.shrink_open b d
  obtain ⟨V,hV,l⟩:=Q.shrink_open r hr
  exact ⟨@Site.piece _ Z s,⟨Z,m,s,rfl,t b d (dvd_mul_left ..)⟩,U∩V,hU.inter hV,
    k.trans ((congrArg (U∩·) l).trans (inter_assoc ..).symm)⟩

theorem regular (p:∀j,Proper (B j)){H:Set (affine K).left→Prop}(q:Selectable H):
    ∃D:Partition (affine K) univ,∀U∈D.pieces,Regular B U ∧H U.support:=(generic B p).all q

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
variable (A:Family K)
omit [Algebra.FiniteType ℂ K] in
theorem whole (h:Full A):range (along A.i)=univ:=by
  apply eq_univ_of_forall
  intro x
  let q:=Schemes.algebraMapOf (along A.p x)
  obtain ⟨y,e⟩:=(Schemes.fiber_range A.p (specMap q)).ge (Schemes.spec_recover _).symm
  rw [←e]
  exact (Schemes.fiber_mem A.p (specMap q) A.i y).mp ((h q).ge (mem_univ y))

theorem proper (d:Split A.p):Proper A:=by
  have q:=(localModel d).curves
  intro x
  have:=(q x).1
  exact ⟨PureIntrinsic.proper (A.top x),(q x).2⟩

variable [LocallyOfFiniteType U.hom][CompactSpace U.left](j:U⟶A.X)(V:Site (affine K))
abbrev openFamily:Family K:=⟨U,PureAtlas.void U,j≫A.p,PureAtlas.mark U⟩
abbrev stratum:=restrict (openFamily A j) V.enter

variable [IsOpenImmersion j.left](w:Omits j A.i) [Smooth V.space.hom]
abbrev Decision:=IsEmpty (Point (stratum A j V).X) ∨ Ready (stratum A j V).p

include w in
theorem decidePiece (d:Split A.p)(r:Reduced A V):Decision A j V:=by
  have l:=w.pull A.p V.enter
  rcases r with r|⟨⟨D⟩⟩
  · left
    refine ⟨fun x=>?_⟩
    have t:=l.le (mem_range_self x)
    apply t
    exact (whole _ r).ge (mem_univ _)
  right
  have:=PureUnordered.immersion A.p V.enter j
  have:LocallyOfFiniteType (pull (j≫A.p) V.enter).hom:=(stratum A j V).finite
  have:CompactSpace (pull (j≫A.p) V.enter).left:=(stratum A j V).compact
  have k:Omits (pullMap A.p V.enter j) D.j:=by rw [Omits,D.real];exact l
  have:PreconnectedSpace (affine V.R).left:=inferInstanceAs (PreconnectedSpace (PrimeSpectrum V.R))
  have y:Constant (D.j≫pr₂ A.p V.enter):=PureUnordered.connected _
  have g:Ready (pullMap A.p V.enter j≫pr₂ A.p V.enter):=PureUnordered.result _ _ k (split d _) y
  rw [Schemes.pullMap_snd] at g
  exact fun {_}=>g

end SharpPeriods.PureUnorderedStrata
