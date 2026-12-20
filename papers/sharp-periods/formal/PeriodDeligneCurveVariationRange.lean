module

public import PeriodDeligneMultipleMarks
public import PeriodSaitoDiagrams.Injections

@[expose] public section

/-! # Variation on zero cohomology and in degree zero -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveVariationRange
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
theorem trivialSystem {S:Space} [Smooth S.hom] {P:GeometricPeriods.Pair S}
    (M:DeligneStrata.Structure P) (u:∀x,Subsingleton (MixedComparison.V P x)) (d l:ℕ) : Both M d l := by
  let f:Empty→BoundaryProjection.Map P P:=Empty.elim
  have v:SaitoDiagrams.Tests f M (fun _ => M) :=
    ⟨fun x => by
      have := u x
      exact le_bot_iff.mp fun y _ => (Submodule.mem_bot _).mpr (Subsingleton.elim ..),
      fun j => j.elim⟩
  exact v.both (fun j => j.elim) (fun j => j.elim)

variable [Curves A] [IsSeparated A.p.left]
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left))
theorem above (k d l:ℕ) : Both (structureOn A g h (k+3)) d l := by
  apply trivialSystem
  intro x
  let y:=original g x
  have : Subsingleton (A.H (k+3) y) :=
    DeligneCurveFlags.above (curves (Curves.small (A:=A) y))
      (DeligneClosedSupports.immersion (fiberMap A.p (specMap y) A.i)) k
  exact ⟨fun s t => (A.transfer g (k+3) x).symm.injective (@Subsingleton.elim _ this _ _)⟩
theorem zero : Both (structureOn A g h 0) 0 1 := by
  apply DeligneDegreeZero.arbitrary _ rfl
  · intro x
    exact DeligneExceptional.automatic (A.backwards g h 0 _ x) (A.transfer g 0 x).symm.injective
      (DeligneCurves.intrinsic _ _ 0).effective
  intro x
  have a := (DeligneTransport.reflects _ (A.transfer g 0 x).symm.injective (A.backwards g h 0 (mixed A 0) x) 0).1
  have e : (mixed A 0 (original g x)).W 0=⊤ := (DeligneCurves.intrinsic _ _ 0).zero rfl
  erw [e,Submodule.comap_top] at a
  exact a.symm

theorem full (q:Full (restrict A g)) (k d l:ℕ) : Both (structureOn A g h k) d l := by
  apply trivialSystem
  intro x
  have s : marking A g x=univ := by
    rw [←spec_recover x];exact q _
  exact PurePunctured.Compactification.whole s k

end SharpPeriods.DeligneCurveVariationRange


end

/-! ## Control of all degrees by two systems on one site -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveVariationRange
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
variable [Curves A] [IsSeparated A.p.left]
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (condition:Prop)
structure Outcome : Prop where
  first : Has (structureOn A g h 1) 0 2
  admissible : condition → Both (structureOn A g h 1) 0 2
  second : Both (structureOn A g h 2) 2 1

theorem has {S:Space} [Smooth S.hom] {P:GeometricPeriods.Pair S} {M:DeligneStrata.Structure P}
    {d l:ℕ} (u:Both M d l) : Has M d l:= ⟨u.1,DeligneSubquotient.realizes u.2⟩
open IntrinsicFibers (start length)
abbrev All := ∀k,Has (structureOn A g h k) (start k) (length k) ∧
    (k≠1 ∨ condition → Both (structureOn A g h k) (start k) (length k))
variable {A g h condition}
theorem Outcome.all (m:Outcome A g h condition) : All A g h condition := by
  intro k
  rcases k with _ | _ | _ | k
  · exact ⟨has (zero A g h),fun _ => zero A g h⟩
  · exact ⟨m.first,fun s => m.admissible (s.resolve_left (not_not.mpr rfl))⟩
  · exact ⟨has m.second,fun _ => m.second⟩
  exact ⟨has (above A g h k _ _),fun _ => above A g h k _ _⟩

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {A:Family K} [Curves A] [IsSeparated A.p.left]
  {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  {g:affine L⟶affine K} {h:A.supports (range g.left)} {condition:Prop},
    Outcome A g h condition → All A g h condition
theorem verified : Claims := @Outcome.all

end SharpPeriods.DeligneCurveVariationRange
