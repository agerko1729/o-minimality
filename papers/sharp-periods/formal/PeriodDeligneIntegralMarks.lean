module

public import PeriodDeligneMultipleMarks

@[expose] public section

/-! # A closed marking is either a whole curve or generically finite -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralMarks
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

open DeligneMarkDichotomy (good)
open DeligneMultipleMarks (Reduced simultaneous full_more)
open DeligneMarkedSites (FiniteFibers)
abbrev Integral (A:Family K):=∀x:Character K,AlgebraicGeometry.IsIntegral (A.top x).left
theorem persists (u:Integral A) : Integral (restrict A g) := by
  intro y
  let e:=fiber A g (specMap y)
  have:=u (original g (specMap y))
  have : IsIso e.inv.left := inferInstance
  exact AlgebraicGeometry.IsIntegral.of_isIso e.inv.left

variable [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left] (p:Integral A)
omit [Algebra.FiniteType ℂ K] in
include p in
theorem finite (x:Character K) (h:origin (specMap x)∈good A) : (A.mark x).Finite := by
  have := p x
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
end SharpPeriods.DeligneIntegralMarks


end

/-! ## Shrinking an integral base preserves the marking dichotomy -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralMarks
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

open DeligneMarkDichotomy (good)
open DeligneMultipleMarks (Reduced simultaneous full_more)
open DeligneMarkedSites (FiniteFibers)
variable [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left] (p:Integral A) (Q:Site (affine K))
include p in
theorem generic : ∃r:Q.R,r≠0 ∧ ∀b:Q.R,(d:b≠0) → r∣b → Dichotomy (restrict A (Q.shrink b d).enter) := by
  let B:=restrict A Q.enter
  have : IsSeparated B.p.left:=inferInstanceAs (IsSeparated (Limits.pullback.snd A.p.left Q.enter.left))
  have : SmoothOfRelativeDimension 1 B.p.left:=inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd A.p.left Q.enter.left))
  have s := either B (persists A Q.enter p)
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

end SharpPeriods.DeligneIntegralMarks


end

/-! ## Generic reduction to a finite étale marking without properness -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralMarks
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

open DeligneMarkDichotomy (good)
open DeligneMultipleMarks (Reduced simultaneous full_more)
open DeligneMarkedSites (FiniteFibers)
omit [Algebra.FiniteType ℂ K] in
theorem marked (a:FiniteAt A) : FiniteFibers (A.i≫A.p) := by
  intro x
  rw [←spec_recover x]
  let z := algebraMapOf x
  have t := (a z).image (along (inclusion A.p (specMap z)))
  refine (t.preimage (along_inj A.i).injOn).subset ?_
  intro y hy
  have e : along A.p (along A.i y)=specMap z := by
    change along (A.i≫A.p) y=specMap z at hy
    rw [along_comp] at hy
    exact hy
  obtain ⟨b,hb⟩ := (fiber_range _ _).superset e
  refine ⟨b,(fiber_mem ..).mpr ?_,hb⟩
  rw [hb]
  exact mem_range_self y

variable [IsSeparated A.p.left] (Q:Site (affine K))
theorem reduce (a:Dichotomy (restrict A Q.enter)) :
    ∃r:Q.R,r≠0 ∧ ∀b:Q.R,(d:b≠0) → r∣b → Reduced A (Q.shrink b d) := by
  rcases a with a|a
  · exact ⟨1,one_ne_zero,fun b d _ => .inl (full_more A Q a b d)⟩
  let B := restrict A Q.enter
  have : IsSeparated B.p.left := inferInstanceAs (IsSeparated (Limits.pullback.snd A.p.left Q.enter.left))

  let m := pr₂ (A.i≫A.p) Q.enter
  have e : B.i≫B.p=m := pullMap_snd ..
  have : LocallyOfFiniteType B.Y.hom := RelativeBetti.IntegralChains.of_closed B.i
  have : CompactSpace B.Y.left := RelativeBetti.IntegralChains.compact B.i
  have : IsSeparated (B.i≫B.p).left := inferInstanceAs (IsSeparated (B.i.left≫B.p.left))
  obtain ⟨r,hr,h⟩ := DeligneMarkedSum.verified (B.i≫B.p) (marked B a)
  refine ⟨r,hr,fun b d t => .inr ?_⟩
  have v : Nonempty (DeligneMarkedSum.Reduction (pr₂ m (principal b))) := by rw [←e];exact h b t d
  have : Algebra.FiniteType ℂ (Away b) := (Q.shrink b d).finite
  exact ⟨DeligneMarkedReduction.provide _ A (DeligneMarkedReduction.splice (A.i≫A.p) Q.enter (principal b) v.some)⟩

end SharpPeriods.DeligneIntegralMarks


end

/-! ## Simultaneous reductions for families with integral curve fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralMarks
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

open DeligneMarkDichotomy (good)
open DeligneMultipleMarks (Reduced simultaneous full_more)
open DeligneMarkedSites (FiniteFibers)
variable {J:Type} [Finite J]
variable (B:J→Family K) [∀j,IsSeparated (B j).p.left] [∀j,SmoothOfRelativeDimension 1 (B j).p.left]
theorem many (p:∀j,Integral (B j)) (Q:Site (affine K)) :
    ∃ V:Site (affine K),(∀j,Reduced (B j) V) ∧ ∃U,IsOpen U ∧ V.support=U∩Q.support := by
  obtain ⟨r,hr,a⟩:=simultaneous (P:=fun j b d => Dichotomy (restrict (B j) (Q.shrink b d).enter))
    (fun j => generic (B j) (p j) Q)
  let T:=Q.shrink r hr
  obtain ⟨b,d,e⟩:=simultaneous (P:=fun j c w => Reduced (B j) (T.shrink c w))
    (fun j => reduce (B j) T (a r hr dvd_rfl j))
  obtain ⟨U,hU,k⟩:=T.shrink_open b d
  obtain ⟨V,hV,l⟩:=Q.shrink_open r hr
  exact ⟨_,e b d dvd_rfl,U∩V,hU.inter hV,k.trans ((congrArg (U∩·) l).trans (inter_assoc ..).symm)⟩

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {J:Type} [Finite J]
  (B:J→Family K) [∀j,IsSeparated (B j).p.left] [∀j,SmoothOfRelativeDimension 1 (B j).p.left],
  (∀j,Integral (B j)) → ∀ Q:Site (affine K),
    ∃ V:Site (affine K),(∀j,Reduced (B j) V) ∧ ∃U,IsOpen U ∧ V.support=U∩Q.support
theorem verified : Claims := @many

end SharpPeriods.DeligneIntegralMarks
