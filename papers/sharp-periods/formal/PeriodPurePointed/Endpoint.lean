module

public import PeriodPurePointed.Subvariation

@[expose] public section

/-! # Forgetting a unique relative endpoint on the open curve -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PurePointed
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

open RelativeBetti (pull)
open DeligneMarked (Mark)
open PureCharts (SpaceOf)
variable {M N:Mark U}
theorem first (n:N.Subsingleton):Injective (DeligneRelativeCup.strip (X:=SpaceOf U) N 1):=by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  change v=0
  obtain ⟨g,t,w⟩:=DeligneEndpoints.representative (X:=SpaceOf U) N ⟨v,hv⟩
  change _=v at w
  rw [←w]
  by_cases a:N.Nonempty
  · obtain ⟨x,e⟩:=a
    exact DeligneEndpoints.killed N g t _ (fun y h=>congrArg g (n h e))
  exact DeligneEndpoints.killed N g t 0 fun y h=>(a ⟨y,h⟩).elim

theorem injects (h:M⊆N)(e:M=∅)(a:N.Subsingleton ∨ N=univ)(k:ℕ):
    Injective (RelativeBetti.pull (k+1) (DeligneExceptional.enlarge h)):=by
  rcases a with a|a
  · subst M
    cases k
    · exact first a
    have:Subsingleton N:=⟨fun x y=>Subtype.ext (a x.prop y.prop)⟩
    exact (RelativeBetti.Local.bijective_pull _ _ (DeligneFiniteMarks.iso h _)).1
  have r:=PurePunctured.Compactification.whole a (k+1)
  exact fun _ _ _=>r.elim _ _

def Single (B:Family K):=∀x,(B.mark x).Subsingleton ∨ B.mark x=univ
variable (B:Family K) (e:IsEmpty (Point B.Y)) (t:V⟶B.X) [IsClosedImmersion t.left]
omit [Algebra.FiniteType ℂ K][IsClosedImmersion t.left] in
include e in
theorem old :DeligneArrows.marks B⊆range (along t):=fun _ ⟨x,_⟩=>(e.false x).elim

omit [Algebra.FiniteType ℂ K] in
theorem into (m:Single (replace B t))(k:ℕ)(x:K→ₐ[ℂ]ℂ):
    Injective (DeligneFamilyMap.field (k+1) (enlarge B t (old B e t)).arrow x):=by
  have u:B.mark x=∅:=eq_empty_iff_forall_notMem.mpr (by
    intro y w
    obtain ⟨z,_⟩:=(Schemes.fiber_mem B.p (specMap x) B.i y).mp w
    exact e.false z)
  rw [DeligneFamilyMap.field,DeligneArrows.enlarged]
  exact injects _ u (m x) k

end SharpPeriods.PurePointed
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PurePointed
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

variable {A B:Family K}[Curves A][Curves B][IsSeparated A.p.left][IsSeparated B.p.left]
  (f:DeligneArrows.Map A B)
  (V:Site (affine K))[Algebra.IsStandardSmooth ℂ V.R][Smooth V.space.hom]
  (g:A.supports V.support)(h:B.supports V.support)(k:ℕ)

theorem transfer (u:∀x,Injective (DeligneFamilyMap.field k f.arrow x))
    (a:Result _ (M A V g k)):Result _ (M B V h k):=by
  have s:DeligneSubflags.Sub (DeligneFamilyMap.arrow V.enter g h k f.arrow) (M B V h k) (M A V g k):=
    ⟨DeligneFamilyMap.into _ _ _ _ _ u,DeligneFamilyMap.maps _ _ _ _ _ (DeligneCurveBase.maps f k)⟩
  have t:=admissible s a.admissible
  exact ⟨PureUnorderedStrata.intrinsic _ _ _ _,(SaitoPolarizations.reads (DeligneSubquotient.realizes t)).1,t,
    fun _ _=>SaitoPolarizations.verified.boundary t⟩

theorem zero: Result _ (M B V h 0):=by
  have t:=(DeligneCurveVariationRange.zero B V.enter h).2
  exact ⟨PureUnorderedStrata.intrinsic _ _ _ _,(SaitoPolarizations.reads (DeligneSubquotient.realizes t)).1,t,
    fun _ _=>SaitoPolarizations.verified.boundary t⟩

def All (A:Family K)[Curves A][IsSeparated A.p.left]
    (V:Site (affine K))[Algebra.IsStandardSmooth ℂ V.R][Smooth V.space.hom](g:A.supports V.support):=
    ∀k,Result _ (M A V g k)

theorem systems (q:∀k x,Injective (DeligneFamilyMap.field (k+1) f.arrow x))
    (r:All A V g):All B V h
  | 0=>zero V h
  | k+1=>transfer f V g h _ (q k) (r (k+1))

end SharpPeriods.PurePointed
