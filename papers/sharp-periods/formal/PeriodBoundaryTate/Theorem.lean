module

public import PeriodBoundaryTate.Comparison
public import PeriodMarkedAdmissibility.Theorem

@[expose] public section

/-!
# Geometric mixed Tate quotient comparison
-/

namespace SharpPeriods.BoundaryTate

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## The simultaneous projection theorem for all regular realizations
-/

section d31result

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryProjection (Map)
open Hodge (Vec)
open AlgebraicBundle (Op)
open HodgeBundles
open Module (finrank)
open AdmissibleBetti (Filtration Weights)
open TateVariation (Cuts Bounded)
variable (f:BoundaryProjection.Map P Q) {l:ℕ}{k:Fin l→ℤ}{W:Filtration P l}
  (w:Weights W k)(b:Bounded w){F:ℤ→Flag P}{a:ℕ→ℤ}(t:Cuts W F a)
variable (hi:f.Integral)(ho:f.Onto)(hk:Lowest f W)
  {d s:ℤ}(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
  (h:MixedFlags.Accepted (source w b t) D)

open BoundaryProjection.Map (Relates MatrixOf)
structure Result : Prop where
  flags : ∃Z,MixedLanguage.extract E Z=target f w b t hi ho hk
  realizes : MixedFlags.Accepted (target f w b t hi ho hk) E
  polarization : ∀i x,FiniteHodge.Positive (TateVariation.full (f.weights w hi ho) i x)
    (((target f w b t hi ho hk).graded.H x i).B)
  projection : f.Projects (source w b t) (target f w b t hi ho hk)
  tests : BoundaryMixed.Both (target f w b t hi ho hk) E
  limits : ∀(c:ℝ)(u:BoundaryInvariance.Frame D c)(v:BoundaryInvariance.Frame E c),Relates u v →
    ∃!g:MatrixOf u v,f.Compares u v g ∧
    ∀(e:ℕ)(he:0<e)(U:u.Chart he {0})(Y:v.Chart he {0}),
      (∀p,(u.Limit U (F p)).map g=v.Limit Y ((target f w b t hi ho hk).G p)) ∧
      (∀i,(u.Limit U ((source w b t).W i)).map g=v.Limit Y ((target f w b t hi ho hk).W i)) ∧
      (∀M,rel u (source w b t) U M ↔ M=localW u (source w b t) U) ∧
      (∀M,rel v (target f w b t hi ho hk) Y M ↔ M=localW v (target f w b t hi ho hk) Y) ∧
      ∀j,(localW u (source w b t) U j).map g=localW v (target f w b t hi ho hk) Y j

include h in
theorem result (hb:BoundaryMixed.MeromorphicTest (source w b t) D) : Result f w b t hi ho hk D E := by
  have q:=accepted f w b t hi ho hk D E h
  refine ⟨(MixedLanguage.characterization _ E E).mp q,q,positive f w b t hi ho hk,projects f w b t hi ho hk,
    both f w b t hi ho hk D E h hb,fun _ u v hr=>?_⟩
  obtain ⟨g,hg,hm⟩:=f.comparison u v hr
  refine ⟨g,⟨hg,fun _ _ U Y=>?_⟩,fun z hz=>hm z hz.1⟩
  have hu:u.Free (source w b t) U:=(BoundaryMixed.unipotent _ D _ _ h U).mp
    ((BoundaryMixed.criterion _ D u.C h).mp ((BoundaryMixed.detect _ D h).mpr hb u.C) u.A.toGerm.germ)
  exact ⟨hodge f w b t hi ho hk h u v U Y hg.1 BoundaryLattice.zero_separate hu,
    weights f w b t hi ho hk h u v U Y hg.1 BoundaryLattice.zero_separate,relative w b t h u U,
    relative (f.weights w hi ho) (f.bounded w _ b) (cuts f t hk) q v Y,
    monodromy f w b t hi ho hk h u v hg.1 U Y⟩

end d31result

/-!
## Marked affine curves and integral quotient presentations
-/

section d31marked

open scoped Classical AlgebraicGeometry Schemes
open DeligneKummer MarkedScheme
open Schemes (affine Point)
open MarkedVariation (a)
variable {B:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]{n m:ℕ}{P:Poles B n}(M:Marks P m)
    {Q:Pair (affine B)}(f:BoundaryProjection.Map (pair M) Q)

structure Quotient : Prop where
  integral : f.Integral
  onto : f.Onto
  lower : ∀x,(f.field x).ker≤bottom M x

namespace Quotient
variable {M f}(q:Quotient M f)
include q in
theorem lowest : Lowest f (W M) := by
  intro x i
  fin_cases i
  · exact q.lower x
  exact le_top

def system : MixedFlags.System Q 2 (TateVariation.weight a) :=
  target f (MarkedScheme.weights M) (MarkedVariation.bounded M) (MarkedVariation.cuts M)
    q.integral q.onto q.lowest
abbrev ImageResult {d s:ℤ}(D:PerversePeriods.Realization (pair M) d)(E:PerversePeriods.Realization Q s) :=
  Result f (MarkedScheme.weights M) (MarkedVariation.bounded M) (MarkedVariation.cuts M)
    q.integral q.onto q.lowest D E
theorem image {d s:ℤ}(D:PerversePeriods.Realization (pair M) d)(E:PerversePeriods.Realization Q s) :
    q.ImageResult D E := by
  obtain ⟨h,h'⟩:=MarkedAdmissibility.admissible M D
  exact result _ _ _ _ _ _ _ D E h (fun _ u hu=>(h' _ u hu).1)

theorem admissible {s:ℤ}(E:PerversePeriods.Realization Q s) :
    MixedFlags.Accepted q.system E ∧ BoundaryMixed.Both q.system E := by
  have h:=q.image (PerversePeriods.canonical _ s) E
  exact ⟨h.realizes,h.tests⟩
theorem fibers (x:Point (affine B))(p:ℤ) :
    ((MarkedVariation.mixed M x 0).W p).map (f.field x)=
        AdmissibleGraded.level (BoundaryMixed.weights q.system x) MarkedWeights.centers p ∧
    ((MarkedVariation.mixed M x 0).F p).map (f.field x)=q.system.G p x := by
  rw [MarkedVariation.weights,MarkedVariation.hodge]
  exact ⟨levels _ (fun _=>rfl) _ _,rfl⟩
end Quotient

end d31marked

/-!
## Geometric mixed Tate quotient comparison
-/

section d31cert

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryProjection (Map)
open Hodge (Vec)
open AlgebraicBundle (Op)
open HodgeBundles
open Module (finrank)

open AdmissibleBetti (Filtration Weights)
open TateVariation (Cuts Bounded)
open DeligneKummer
open Schemes (affine)
structure Claims : Prop where
  transverse : ∀ (S:Schemes.Space)[Smooth S.hom](P Q:Pair S)(f:BoundaryProjection.Map P Q)
    (d s:ℤ)(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)(G:ℤ→Flag P),
    HodgeFlags.Variation D G → (∀p,MixedFlags.Constant (f.sub (G p))) → HodgeFlags.Variation E (f.sub ∘ G)
  projection : ∀ (S:Schemes.Space)[Smooth S.hom](P Q:Pair S)(f:BoundaryProjection.Map P Q)
    (l:ℕ)(k:Fin l→ℤ)(W:Filtration P l)(w:Weights W k)(b:Bounded w)(F:ℤ→Flag P)(a:ℕ→ℤ)
    (t:Cuts W F a)(hi:f.Integral)(ho:f.Onto)(hk:Lowest f W)
    (d s:ℤ)(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s),
      MixedFlags.Accepted (source w b t) D → BoundaryMixed.MeromorphicTest (source w b t) D →
        Result f w b t hi ho hk D E
  marked : ∀(B:Type)[CommRing B][Algebra ℂ B][Smooth (affine B).hom](n m:ℕ)(P:Poles B n)(M:Marks P m)
    (Q:Pair (affine B))(f:BoundaryProjection.Map (MarkedScheme.pair M) Q)(q:Quotient M f)
    (d s:ℤ)(D:PerversePeriods.Realization (MarkedScheme.pair M) d)(E:PerversePeriods.Realization Q s),
      q.ImageResult D E ∧ MixedFlags.Accepted q.system E ∧ BoundaryMixed.Both q.system E ∧
      ∀x p, ((MarkedVariation.mixed M x 0).W p).map (f.field x)=
        AdmissibleGraded.level (BoundaryMixed.weights q.system x) MarkedWeights.centers p ∧
        ((MarkedVariation.mixed M x 0).F p).map (f.field x)=q.system.G p x

theorem verified : Claims where
  transverse _ _ _ _ f _ _ D E := variation f D E
  projection _ _ _ _ f _ _ _ w b _ _ t hi ho hk _ _ D E:=result f w b t hi ho hk D E
  marked _ _ _ _ _ _ _ _ _ _ q _ _ D E:=⟨q.image D E,(q.admissible E).1,(q.admissible E).2,q.fibers⟩

end d31cert

end
end SharpPeriods.BoundaryTate
