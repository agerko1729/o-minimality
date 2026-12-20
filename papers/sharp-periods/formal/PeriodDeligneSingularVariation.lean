module

public import PeriodDeligneFamilyModel
public import PeriodDeligneDegreeZero

@[expose] public section

/-! # The mixed system of the original singular pair on the restricted base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSingularVariation
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)

open DeligneFamilyModel (Presentation)
open DeligneSubquotient (Both Has)
open DeligneStrata (Variation)
open DeligneProjectiveCurves (ClassicalFibers Simple profile)
open DeligneProjectiveVariation (Systems)

variable {A B} (T:Presentation A B) [IsSeparated A.p.left] [PureAt B.p B.i]
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:B.supports (range g.left))
    (q:T.J.supports (range g.left))

abbrev mixed (k:ℕ) := A.mixed g h k (T.mixed k)
theorem zero : Both (mixed T g h 0) 0 1 := by
  apply DeligneDegreeZero.arbitrary _ rfl
  · intro x
    exact DeligneExceptional.automatic (A.backwards g h 0 _ x) (A.transfer g 0 x).symm.injective
      ((T.large _).ready 0)
  intro x
  have a := (DeligneTransport.reflects _ (A.transfer g 0 x).symm.injective (A.backwards g h 0 (T.mixed 0) x) 0).1
  have e : (T.mixed 0 (DeligneRealizations.original g x)).W 0=⊤ :=
    ((DeligneCurveDegrees.step ((T.large (DeligneRealizations.original g x)).full 0) 0).2.trans (ite_eq_right (by decide)))
  erw [e,Submodule.comap_top] at a
  exact a.symm

structure Conclusion (k:ℕ) : Prop where
  source : Systems B.p B.i k g v
  first : 1≤k → Has (mixed T g h 1) 0 2
  boundary : 1≤k → DeligneSystems.Admissible (DeligneProjectiveVariation.M B.p B.i 1 g v) 0 2 →
    Both (mixed T g h 1) 0 2
  simple : 1≤k → Simple B.p B.i → Both (mixed T g h 1) 0 2
  other : ∀n≤k,n≠1 → Both (mixed T g h n) n 1

include q in
theorem conclude [IsFinite (B.i≫B.p).left] (k:ℕ) (s:Systems B.p B.i k g v) : Conclusion T g h v k := by
  have a (e:1≤k) (b:DeligneSystems.Admissible (DeligneProjectiveVariation.M B.p B.i 1 g v) 0 2) :
      Both (mixed T g h 1) 0 2 :=
    T.transfer g h v q (a:=true) (k:=1) (d:=0) (l:=2) (by decide) ⟨s.variation 1 e,b⟩
  refine ⟨s,fun e => T.transfer g h v q (a:=false) (k:=1) (d:=0) (l:=2) (by decide)
    ⟨s.variation 1 e,s.first e⟩,a,fun e r => a e (DeligneProjectiveCurves.admissible B.p B.i k g v r s e),?_⟩
  intro n hn b
  rcases n with _|n
  · exact zero T g h
  exact T.transfer g h v q (a:=true) (k:=n+1) (d:=n+1) (l:=1) (Nat.succ_pos _) ⟨s.variation _ hn,s.other _ hn b⟩
end SharpPeriods.DeligneSingularVariation


end

/-! ## Simultaneous stratification of the singular, enlarged and smooth pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSingularVariation
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)

open DeligneFamilyModel (Presentation)
open DeligneSubquotient (Both Has)
open DeligneStrata (Variation)
open DeligneProjectiveCurves (ClassicalFibers Simple profile)
open DeligneProjectiveVariation (Systems)

variable {A B} (T:Presentation A B) [IsSeparated A.p.left] [PureAt B.p B.i]
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:B.supports (range g.left))
    (q:T.J.supports (range g.left))

def Piecewise (k:ℕ) (U:Piece (affine K)) : Prop :=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R)
    (hs:Smooth V.space.hom) (u:A.supports V.support) (v:B.supports V.support),
    @Site.piece _ V hs=U ∧ T.J.supports V.support ∧ Conclusion T V.enter u v k
def Stratified (k:ℕ) := ∃D:Partition (affine K) univ,∀U∈D.pieces,Piecewise T k U

variable [IsFinite (B.i≫B.p).left] [Etale (B.i≫B.p).left] [Smooth B.p.left] [IsSeparated B.p.left]
theorem partition (c:DeligneProjectiveVariation.Fibers B.p) (k:ℕ) : Stratified T k := by
  have : IsLocallyNoetherian B.X.left := LocallyOfFiniteType.isLocallyNoetherian B.X.hom
  have : AlgebraicGeometry.IsNoetherian B.X.left := ⟨⟩
  obtain ⟨m,C,R,⟨E⟩⟩ := Schemes.finite_type B.p B.i
  have w := (selectable A.p A.i).both (selectable T.J.p T.J.i)
  obtain ⟨D,r⟩ := (DeligneFamilies.sites B.p B.i R k).partition (selectable B.p B.i) ⊤ w
  refine ⟨D,fun U t => ?_⟩
  obtain ⟨⟨V,hs,he,rfl,j⟩,u,s,b⟩ := r U t
  have : Smooth (affine V.R).hom := hs
  have : Algebra.IsStandardSmooth ℂ V.R := he
  refine ⟨V,he,hs,s,u,rfl,b,conclude T V.enter s u b k ?_⟩
  apply DeligneProjectiveVariation.systems B.p B.i k V.enter u c
  intro n a
  obtain ⟨P⟩ := DeligneBasis.get _ _ (j n a)
  exact DeligneStrata.variation B.p B.i R E n V.enter u P

end SharpPeriods.DeligneSingularVariation


end

/-! ## Unconditional graded-polarized strata for finite projective modifications -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSingularVariation
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)

open DeligneFamilyModel (Presentation)
open DeligneSubquotient (Both Has)
open DeligneStrata (Variation)
open DeligneProjectiveCurves (ClassicalFibers Simple profile)
open DeligneProjectiveVariation (Systems)

variable {A B} (T:Presentation A B) [IsSeparated A.p.left]
def Solved (k:ℕ) := ∃b:PureAt B.p B.i,@Stratified _ _ _ _ _ _ T _ b k
variable [IsFinite (B.i≫B.p).left] [Etale (B.i≫B.p).left] [IsSeparated B.p.left]
theorem geometric [Smooth B.p.left] (r:ClassicalFibers B.p) (k:ℕ) : Solved T k := by
  have c : DeligneProjectiveVariation.Fibers B.p := fun x => profile (r x)
  have a := DeligneProjectiveVariation.pure B.p B.i c
  exact ⟨a,partition T c k⟩
theorem curves [SmoothOfRelativeDimension 1 B.p.left] (s:DeligneProjectiveCurves.Curves B.p) (k:ℕ) : Solved T k := by
  have := SmoothOfRelativeDimension.smooth 1 B.p.left
  exact geometric T (DeligneProjectiveCurves.family B.p s) k

structure Claims : Prop where
  geometric : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A B:Family K} (T:Presentation A B) [IsSeparated A.p.left]
    [IsFinite (B.i≫B.p).left] [Etale (B.i≫B.p).left] [IsSeparated B.p.left] [Smooth B.p.left],
    ClassicalFibers B.p → ∀k,Solved T k
  curves : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A B:Family K} (T:Presentation A B) [IsSeparated A.p.left]
    [IsFinite (B.i≫B.p).left] [Etale (B.i≫B.p).left] [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left],
    DeligneProjectiveCurves.Curves B.p → ∀k,Solved T k
theorem verified : Claims := ⟨@geometric,@curves⟩
end SharpPeriods.DeligneSingularVariation
