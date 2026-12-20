module

public import PeriodDeligneCurveFamilies

@[expose] public section

/-! # A closed family marking is generically total or fiberwise finite -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkDichotomy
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
abbrev good := A.p.left '' (range A.i.left)ᶜ
variable [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left] (p:Proper A)
omit [Algebra.FiniteType ℂ K] in
include p in
theorem finite (x:Character K) (h:origin (specMap x)∈good A) : (A.mark x).Finite := by
  have := (p x).2
  have : SmoothOfRelativeDimension 1 (A.top x).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd A.p.left (specMap x).left))
  let f:=inclusion A.p (specMap x)
  let C:=f.left ⁻¹' range A.i.left
  have b : IsClosed C:=A.i.left.isClosedEmbedding.isClosed_range.preimage f.left.continuous
  have v : C≠univ := by
    obtain ⟨y,hy,e⟩:=h
    have r : y∈range f.left := by
      rw [show range f.left=A.p.left ⁻¹' range (specMap x).left from Scheme.Pullback.range_fst _ _]
      change A.p.left y∈range (specMap x).left
      rw [e];exact mem_range_self _
    obtain ⟨z,rfl⟩:=r
    exact fun w => hy (show z∈C from w.symm ▸ mem_univ z)
  have a:=DeligneCurveConductor.closed (A.top x) (DeligneDimensionOne.smooth _) b v
  refine (a.preimage (origin_injective (X:=A.top x)).injOn).subset fun y hy => ?_
  obtain ⟨w,hw⟩:=(fiber_mem A.p (specMap x) A.i y).mp hy
  exact ⟨origin w,congrArg origin hw⟩

def Full := ∀x:Character K,A.mark x=univ
def FiniteAt := ∀x:Character K,(A.mark x).Finite
omit [Algebra.FiniteType ℂ K] in
include p in
theorem either : Full A ∨ ∃b:K,b≠0 ∧ ∀x:Character K,x b≠0 → (A.mark x).Finite := by
  have : Smooth A.p.left := SmoothOfRelativeDimension.smooth 1 _
  have : IsOpen (good A) := A.p.left.isOpenMap _ A.i.left.isClosedEmbedding.isClosed_range.isOpen_compl
  by_cases h:(good A).Nonempty
  · right
    obtain ⟨z,hz⟩:=h
    obtain ⟨_,⟨b,rfl⟩,e,q⟩:=PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz this
    exact ⟨b,fun t => e (t.symm ▸ z.asIdeal.zero_mem),fun x a =>
      finite A p x (q ((DeligneQuasiFinite.basic b x).mpr a))⟩
  left
  have : LocallyOfFiniteType A.Y.hom:=RelativeBetti.IntegralChains.of_closed A.i
  refine fun x => eq_univ_of_forall fun y => (fiber_mem ..).mpr ?_
  rw [Schemes.closed_image A.i]
  by_contra! t
  exact h ⟨_,_,t,rfl⟩
end SharpPeriods.DeligneMarkDichotomy


end

/-! ## Invariance under restriction of the base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkDichotomy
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
omit [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L] in
theorem status (x:Point (affine L)) :
    ((marking A g x).Finite ↔ (A.mark (original g x)).Finite) ∧
    (marking A g x=univ ↔ A.mark (original g x)=univ) := by
  let e:=fiber A g x
  let r:=along e.hom
  have b:Bijective r:=by
    have : IsIso e.hom.left:=inferInstance
    refine ⟨along_inj e.hom,fun z => ⟨along e.inv z,?_⟩⟩
    change (z≫e.inv)≫e.hom=z
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have w : marking A g x=r ⁻¹' A.mark (original g x) := by
    ext y;exact DeligneFiberChange.iff_mem ..
  rw [w]
  refine ⟨⟨fun h => ?_,fun h => h.preimage b.1.injOn⟩,?_,fun h => by rw [h];rfl⟩
  · rw [←b.2.image_preimage (A.mark (original g x))];exact h.image r
  exact fun h => b.2.preimage_injective (h.trans preimage_univ.symm)

def Dichotomy := Full A ∨ FiniteAt A
variable [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left] (p:Proper A) (Q:Site (affine K))
include p in
theorem generic : ∃r:Q.R,r≠0 ∧ ∀b:Q.R,(d:b≠0) → r∣b → Dichotomy (restrict A (Q.shrink b d).enter) := by
  let B:=restrict A Q.enter
  have : IsSeparated B.p.left:=inferInstanceAs (IsSeparated (Limits.pullback.snd A.p.left Q.enter.left))
  have : SmoothOfRelativeDimension 1 B.p.left:=inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd A.p.left Q.enter.left))
  have s := either B (DeligneCurveFamilies.proper A Q.enter p)
  have e (b:Q.R) (d:b≠0) (x:Character (Away b)) :
      original (Q.shrink b d).enter (specMap x)=original Q.enter (specMap (original (principal b) (specMap x))) := by
    apply spec_inj
    exact (DeligneImages.same (DeligneRealizations.equality _) _).trans
      ((Category.assoc (specMap x) (principal b) Q.enter).symm.trans
        ((congrArg (along Q.enter) (DeligneImages.same (DeligneRealizations.equality (principal b)) _).symm).trans
        (DeligneImages.same (DeligneRealizations.equality Q.enter) _).symm))

  rcases s with s|⟨r,hr,s⟩
  · refine ⟨1,one_ne_zero,fun b d _ => .inl fun x => ?_⟩
    apply (status A _ (specMap x)).2.mpr
    rw [e b d x]
    exact (status A _ _).2.mp (s _)
  refine ⟨r,hr,fun b d h => .inr fun x => ?_⟩
  apply (status A _ (specMap x)).1.mpr
  rw [e b d x]
  apply (status A _ _).1.mp
  refine s _ fun a => ?_
  change Character (Away b) at x
  have t:original (principal b) (specMap x) b≠0 := by
    apply (Schemes.principal_mem ..).mp
    have w : specMap (original (principal b) (specMap x))=along (principal b) (specMap x) := DeligneImages.same (DeligneRealizations.equality (principal b)) _
    rw [w];exact ⟨origin (specMap x),rfl⟩
  obtain ⟨w,hw⟩:=h
  exact t (by conv_lhs => arg 2;rw [hw]
              rw [map_mul,a,zero_mul])

end SharpPeriods.DeligneMarkDichotomy


end

/-! ## Checked generic dichotomy -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkDichotomy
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
def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  (A:Family K) [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left],
  Proper A → ∀ Q:Site (affine K), ∃r:Q.R,r≠0 ∧ ∀b:Q.R,(d:b≠0) → r∣b →
    Dichotomy (restrict A (Q.shrink b d).enter)
theorem verified : Claims := @generic

end SharpPeriods.DeligneMarkDichotomy
