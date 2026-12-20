module

public import PeriodDeligneMarkDichotomy

@[expose] public section

/-! # Simultaneous reduction of several algebraic markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMultipleMarks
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
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
    (g:affine L⟶affine K)

open DeligneMarkDichotomy (Dichotomy Full FiniteAt status)
open DeligneMarkedReduction (Data)
open DeligneMarkedModel (Eligible)
def Reduced (Q:Site (affine K)) := Full (restrict A Q.enter) ∨ Nonempty (Data Q.enter A)

theorem full_more (Q:Site (affine K)) (s:Full (restrict A Q.enter))
    (b:Q.R) (d:b≠0) : Full (restrict A (Q.shrink b d).enter) := by
  intro x
  change Character (Away b) at x
  apply (status A _ (specMap x)).2.mpr
  have e : original (Q.shrink b d).enter (specMap x)=original Q.enter (specMap (original (principal b) (specMap x))) := by
    apply spec_inj
    exact (DeligneImages.same (DeligneRealizations.equality _) _).trans
      ((Category.assoc (specMap x) (principal b) Q.enter).symm.trans
        ((congrArg (along Q.enter) (DeligneImages.same (DeligneRealizations.equality (principal b)) _).symm).trans
        (DeligneImages.same (DeligneRealizations.equality Q.enter) _).symm))
  exact (congrArg (fun y => A.mark y=univ) e).mpr ((status A _ _).2.mp (s _))

variable [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left] (p:Proper A) (Q:Site (affine K))
include p in
theorem reduce (a:Dichotomy (restrict A Q.enter)) :
    ∃r:Q.R,r≠0 ∧ ∀b:Q.R,(d:b≠0) → r∣b → Reduced A (Q.shrink b d) := by
  rcases a with a|a
  · exact ⟨1,one_ne_zero,fun b d _ => .inl (full_more A Q a b d)⟩
  let B := restrict A Q.enter
  have : IsSeparated B.p.left := inferInstanceAs (IsSeparated (Limits.pullback.snd A.p.left Q.enter.left))
  have : SmoothOfRelativeDimension 1 B.p.left :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd A.p.left Q.enter.left))
  have : Eligible B := ⟨DeligneProjectiveCurves.family B.p
    (DeligneIntrinsicFamilies.projective B (DeligneCurveFamilies.proper A Q.enter p)),a⟩
  let m := pr₂ (A.i≫A.p) Q.enter
  have e : B.i≫B.p=m := pullMap_snd ..
  have : LocallyOfFiniteType B.Y.hom := RelativeBetti.IntegralChains.of_closed B.i
  have : CompactSpace B.Y.left := RelativeBetti.IntegralChains.compact B.i
  have : IsSeparated (B.i≫B.p).left := inferInstanceAs (IsSeparated (B.i.left≫B.p.left))
  obtain ⟨r,hr,h⟩ := DeligneMarkedSum.verified (B.i≫B.p) (DeligneMarkedModel.finite B)
  refine ⟨r,hr,fun b d t => .inr ?_⟩
  have v : Nonempty (DeligneMarkedSum.Reduction (pr₂ m (principal b))) := by rw [←e];exact h b t d
  have : Algebra.FiniteType ℂ (Away b) := (Q.shrink b d).finite
  exact ⟨DeligneMarkedReduction.provide _ A (DeligneMarkedReduction.splice (A.i≫A.p) Q.enter (principal b) v.some)⟩

end SharpPeriods.DeligneMultipleMarks


end

/-! ## One site for all the curve families -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMultipleMarks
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
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
    (g:affine L⟶affine K)

open DeligneMarkDichotomy (Dichotomy Full FiniteAt status)
open DeligneMarkedReduction (Data)
open DeligneMarkedModel (Eligible)
variable {J:Type} [Finite J]
theorem simultaneous {R:Type} [CommRing R] [IsDomain R] {P:J→(b:R)→b≠0→Prop}
    (h:∀j,∃r:R,r≠0 ∧ ∀b,(d:b≠0) → r∣b → P j b d) :
    ∃r:R,r≠0 ∧ ∀b,(d:b≠0) → r∣b → ∀j,P j b d := by
  let := Fintype.ofFinite J
  choose r hr a using h
  exact ⟨∏j,r j,Finset.prod_ne_zero_iff.mpr (fun j _ => hr j),
    fun b d s j => a j b d ((Finset.dvd_prod_of_mem r (Finset.mem_univ j)).trans s)⟩

variable (B:J→Family K) [∀j,IsSeparated (B j).p.left] [∀j,SmoothOfRelativeDimension 1 (B j).p.left]
theorem generic (p:∀j,Proper (B j)) (Q:Site (affine K)) :
    ∃ V:Site (affine K),(∀j,Reduced (B j) V) ∧ ∃U,IsOpen U ∧ V.support=U∩Q.support := by
  obtain ⟨r,hr,a⟩:=simultaneous (P:=fun j b d => Dichotomy (restrict (B j) (Q.shrink b d).enter))
    (fun j => DeligneMarkDichotomy.generic (B j) (p j) Q)
  let T:=Q.shrink r hr
  obtain ⟨b,d,e⟩:=simultaneous (P:=fun j c w => Reduced (B j) (T.shrink c w))
    (fun j => reduce (B j) (p j) T (a r hr dvd_rfl j))
  obtain ⟨U,hU,k⟩:=T.shrink_open b d
  obtain ⟨V,hV,l⟩:=Q.shrink_open r hr
  exact ⟨_,e b d dvd_rfl,U∩V,hU.inter hV,k.trans ((congrArg (U∩·) l).trans (inter_assoc ..).symm)⟩

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {J:Type} [Finite J]
  (B:J→Family K) [∀j,IsSeparated (B j).p.left] [∀j,SmoothOfRelativeDimension 1 (B j).p.left],
  (∀j,Proper (B j)) → ∀ Q:Site (affine K),
    ∃ V:Site (affine K),(∀j,Reduced (B j) V) ∧ ∃U,IsOpen U ∧ V.support=U∩Q.support
theorem verified : Claims := @generic

end SharpPeriods.DeligneMultipleMarks
