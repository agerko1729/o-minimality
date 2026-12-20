module

public import PeriodDeligneIntegralMarks
public import PeriodDeligneOrderedOpenCurves
public import PeriodSaitoDiagrams.Surjections

@[expose] public section

/-! # Admissibility through a strict subspace or quotient of arbitrary weights -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenCurveSystems
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneCurveVariationRange (Outcome All)
open DeligneMultipleMarks (Reduced)
open DeligneCurveFamilies (model)

open IntrinsicFibers (Product)
open PurePunctured (Compactification)
section
variable {S:Space} [Smooth S.hom] {P Q:GeometricPeriods.Pair S}
    {M:DeligneStrata.Structure P} {N:DeligneStrata.Structure Q}
    (f:BoundaryProjection.Map P Q) (a:DeligneDescentFlags.Maps f M N) {d l:ℕ}
include a
theorem injects (p:DeligneInjection.Into f) (m:Admissible N d l) : Admissible M d l := by
  have e:SaitoDiagrams.Tests (fun _:Unit=>f) M (fun _=>N):=by
    refine ⟨fun x=>?_,fun _=>a⟩
    change (⨅_:Unit,(f.field x).ker)=⊥
    rw [iInf_const]
    exact LinearMap.ker_eq_bot.mpr (p x)
  exact e.admissible (fun _=>m)
theorem projects (p:f.Onto) (m:Admissible M d l) : Admissible N d l := by
  have e:SaitoDiagrams.Lifts (fun _:Unit=>f) (fun _=>M) N:=by
    refine ⟨fun x=>?_,fun _=>a⟩
    change (⨆_:Unit,(f.field x).range)=⊤
    rw [iSup_const]
    exact LinearMap.range_eq_top.mpr (p x)
  exact e.admissible (fun _=>m)
end

variable [Curves A] [IsSeparated A.p.left]
    {J L:Type} [CommRing J] [Algebra ℂ J] [Algebra.FiniteType ℂ J] {g:affine J⟶affine K}
    (D:DeligneMarkedReduction.Data g A)
    [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (t:affine L⟶affine J) (u:A.supports (range (t≫g).left))
    (v:(model A g D).supports (range t.left)) (k:ℕ)
theorem compare {d l:ℕ} :
    Admissible (structureOn (model A g D) t v k) d l → Admissible (structureOn A (t≫g) u k) d l := by
  let s:=DeligneMarkedArrows.comparison D t
  exact injects (DeligneMarkedArrows.map u v k s.map)
    (DeligneCurveBase.respects u v k s.map) (fun x => (s.bijective x k).1)

end SharpPeriods.DeligneOpenCurveSystems


end

/-! ## Replacing arbitrary moving labels by their finite étale reduction -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenCurveSystems
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneCurveVariationRange (Outcome All)
open DeligneMultipleMarks (Reduced)
open DeligneCurveFamilies (model)

open IntrinsicFibers (Product)
open PurePunctured (Compactification)
variable [Curves A] [IsSeparated A.p.left] {X:Space} (E:Compactification X) (e:Product A.p X)
    {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    [ConnectedSpace (affine L).left] (g:affine L⟶affine K) (u:A.supports (range g.left))
include E e in
theorem first [IsFinite (A.i≫A.p).left] [Etale (A.i≫A.p).left] : Admissible (structureOn A g u 1) 0 3 := by
  let P:=A.into g u 1
  have : IsFinite (P.i≫P.p).left:=IsotrivialCurves.finiteOn A.p A.i 1 g u
  have : Etale (P.i≫P.p).left:=IsotrivialCurves.etaleOn A.p A.i 1 g u
  rw [DeligneFiberSystems.computes]
  exact DeligneOrderedOpenCurves.verified P E (e.pull g) rfl

variable (V:Site (affine K)) (a:A.supports V.support)
include E e a in
theorem reduced (q:Reduced A V) (b:V.R) (d:b≠0) [Algebra.IsStandardSmooth ℂ (Away b)] [Smooth (affine (Away b)).hom]
    (h:A.supports (range (principal b≫V.enter).left)) : Admissible (structureOn A (principal b≫V.enter) h 1) 0 3 := by
  rcases q with w|⟨⟨D⟩⟩
  · exact (DeligneCurveVariationRange.full A (principal b≫V.enter) h
      (DeligneMultipleMarks.full_more A V w b d) 1 0 3).2
  let B:=model A V.enter D
  have : IsFinite (B.i≫B.p).left := D.finite
  have : Etale (B.i≫B.p).left := D.etale
  have v : B.supports univ := by
    change Productive _ (range (along D.j)) _
    rw [D.real]
    exact a.restricted _ _ _ Subset.rfl
  have y : B.supports (range (principal b).left) := v.mono (preimage_mono (subset_univ _))
  have : IsDomain (Away b):=(V.shrink b d).domain
  have : ConnectedSpace (affine (Away b)).left:=inferInstanceAs (ConnectedSpace (PrimeSpectrum (Away b)))
  exact compare A D (principal b) h y 1 (first B E (e.pull V.enter) (principal b) y)

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    (A:Family K) [Curves A] [IsSeparated A.p.left] {X:Space} (_:Compactification X) (_:Product A.p X)
    (V:Site (affine K)) (_:A.supports V.support) (_:Reduced A V) (b:V.R) (_:b≠0)
    [Algebra.IsStandardSmooth ℂ (Away b)] [Smooth (affine (Away b)).hom]
    (h:A.supports (range (principal b≫V.enter).left)),Admissible (structureOn A (principal b≫V.enter) h 1) 0 3
theorem verified : Claims:=@reduced
end SharpPeriods.DeligneOpenCurveSystems
