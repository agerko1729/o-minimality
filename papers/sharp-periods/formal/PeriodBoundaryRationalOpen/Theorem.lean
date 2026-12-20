module

public import PeriodBoundaryDimension.Theorem

@[expose] public section

/-!
# Equivalence between the geometric generic and dense-open tests
-/

namespace SharpPeriods.BoundaryRationalOpen

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Closed relative loci and finite removal of points
-/

section d84good

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (Point along affine cut specMap)
open DeligneRationalCurves (Points locus)
open MarkedScheme (atPt Pt)
open BoundaryPointBranches (Good Small)
open BoundaryRelative (Peel Closed)
open BoundaryUnion (contains)
open DeligneNormalization (cut_iff)
variable {R S:Type}[CommRing R][CommRing S][Algebra ℂ R][Algebra ℂ S]
  {V D:Set (Points R)}{U:Set (Points S)}

def Fits (V:Set (Points R)):Prop:=∀p∈minimalPrimes R,(¬locus p⊆V)→Small ℂ (R⧸p)
theorem mem (p:Ideal R)(x:Pt R):x∈locus p ↔ p≤RingHom.ker (atPt x):=by
  have e:specMap (atPt x)=x:=(Schemes.affineHomeo R).apply_symm_apply _
  exact (iff_of_eq (congrArg (fun b=>b∈locus p) e.symm)).trans (cut_iff p (atPt x))

variable [Algebra.FiniteType ℂ R]
theorem containment (I p:Ideal R)(hp:p.IsPrime):locus p⊆locus I ↔ I≤p:=by
  refine ⟨fun h=>Classical.byContradiction (fun u=>BoundaryChartModel.off I p hp u h),fun t z hz=>?_⟩
  exact (mem I z).mpr (t.trans ((mem p z).mp hz))

theorem fits (I:Ideal R):Fits (locus I) ↔ Good ℂ I:=by
  unfold Fits Good
  refine forall_congr' fun p=>forall_congr' fun hp=>?_
  rw [containment I p hp.isPrime]

theorem outside (t:Closed V)(p:Ideal R)(hp:p.IsPrime)(u:¬locus p⊆V)
    {I:Ideal R}(s:locus p \ V⊆locus I):I≤p:=by
  obtain ⟨J,rfl⟩:=t
  obtain ⟨b,hb,hn⟩:=Set.not_subset.mp (mt (containment J p hp).mpr u)
  intro a ha
  have v:a*b∈p:=AlgebraicBundleExtension.detects p hp.isRadical (fun x hx=>by
    rw [map_mul]
    have h:specMap x∈locus p:=(cut_iff _ x).mpr hx
    by_cases e:specMap x∈locus J
    · rw [show x b=0 from (cut_iff _ x).mp e hb,mul_zero]
    rw [show x a=0 from (cut_iff _ x).mp (s ⟨h,e⟩) ha,zero_mul])
  exact (hp.mem_or_mem v).resolve_right hn

theorem finite (c:Closed V)(p:Ideal R)(hp:p.IsPrime)(u:¬locus p⊆V)
    (s:(locus p\V).Finite):p.IsMaximal:=by
  let Z:=locus p\V
  have:=s.to_subtype
  let _:=Fintype.ofFinite Z
  let J:Z→Ideal R:=fun x=>RingHom.ker (atPt x.val)
  have h:⨅x,J x≤p:=outside c p hp u (fun x hx=>(mem _ x).mpr (iInf_le J ⟨x,hx⟩))
  have:=hp
  obtain ⟨x,hx⟩:=contains J p h
  have k:(J x).IsMaximal:=RingHom.ker_isMaximal_of_surjective _ (fun v=>⟨algebraMap ℂ R v,(atPt x.val).commutes v⟩)
  exact k.eq_of_le hp.ne_top hx ▸ k

theorem Fits.restore (t:Fits D)(c:Closed V)(v:(D\V).Finite):Fits V:=by
  intro p hp b
  by_cases h:locus p⊆D
  · exact .inl (BoundaryPointBranches.maximal p (finite c p hp.isPrime b (v.subset (sdiff_subset_sdiff_left h))))
  exact t p hp h

end d84good

/-!
## Specialization through quotient rings inducing an isomorphism off the marking
-/

section d84peel

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (Point along affine cut specMap)
open DeligneRationalCurves (Points locus)
open MarkedScheme (atPt Pt)
open BoundaryPointBranches (Good Small)
open BoundaryRelative (Peel Closed)
open BoundaryUnion (contains)
open DeligneNormalization (cut_iff)
variable {R S:Type}[CommRing R][CommRing S][Algebra ℂ R][Algebra ℂ S]
  {V D:Set (Points R)}{U:Set (Points S)}

open BoundarySupport (Within push_min residue)
variable [Algebra.FiniteType ℂ R] {f:R→ₐ[ℂ]S}(t:Peel f U V)

include t in
theorem descends (h:Fits U):Fits V:=by
  obtain ⟨I,rfl⟩:=t.closed
  have w:Within f I:=by
    intro p hp b
    refine outside t.closed p hp (mt (containment I p hp).mp b) ?_
    rintro x ⟨_,h'⟩
    obtain ⟨y,rfl⟩:=t.onto h'
    apply (mem _ _).mpr
    rw [MarkedScheme.along]
    intro v hv
    change atPt y (f v)=0
    rw [show f v=0 from hv,map_zero]
  intro p hp u
  obtain ⟨l,e⟩:=push_min f t.surj w hp (mt (containment I p hp.isPrime).mpr u)
  have a:¬locus (p.map f)⊆U:=by
    obtain ⟨x,hx,h'⟩:=Set.not_subset.mp u
    obtain ⟨y,rfl⟩:=t.onto h'
    intro v
    apply h'
    apply t.locus.le
    apply v
    apply (mem _ _).mpr
    apply Ideal.map_le_iff_le_comap.mpr
    have r:=(mem _ _).mp hx
    rw [MarkedScheme.along] at r
    exact r
  let b:=(residue f t.surj (p.map f)).symm.trans (Ideal.quotientEquivAlgOfEq ℂ e)
  exact (h _ l a).transfer (RingEquiv.refl ℂ) b.toRingEquiv b.commutes

open BoundaryUnion (ideal branch Birational)
open BoundaryCanonical (Probe)
theorem normalized {ι:Type}[Fintype ι](C:ι→Probe R)(h:∀j,Birational (C j))
    (u:∀x:R,(∀j,(C j).f x=0)→IsNilpotent x):Fits V:=by
  intro p hp _
  have:=hp.isPrime
  have t:⨅j,ideal (C j) ≤ p:=by
    intro v hv
    exact hp.isPrime.isRadical.radical.le (Ideal.radical_mono bot_le (u v (Ideal.mem_iInf.mp hv)))
  obtain ⟨j,hj⟩:=contains _ _ t
  have:=DeligneNormalizedLine.domain (C j).P
  have b:(ideal (C j)).IsPrime:=RingHom.ker_isPrime (C j).f
  have eqn:ideal (C j)=p:=le_antisymm hj (hp.2 ⟨b,bot_le⟩ hj)
  subst p
  right
  let A:DeligneRationalCurves.Chart (R⧸ideal (C j)):=⟨_,_,branch (C j),h j⟩
  exact ⟨inferInstance,DeligneRationalExistence.criterion.mpr ⟨A⟩⟩

end d84peel

/-!
## Extracting rationality from the specialized normalization maps
-/

section d84atlas

open scoped Classical Schemes TensorProduct AffineRings AlgebraicGeometry
open Schemes (Point along affine cut specMap principal)
open DeligneRationalCurves (Points locus)
open MarkedScheme (atPt Pt)
open BoundarySpreading (injects large unit)
open BoundarySupport (Off support mark retained)
open BoundaryPointBranches (Good At add)
open BoundaryGeneric (FieldOf)
open BoundaryAffine (T site map)
open BoundaryAffine.Fiber (Q quot)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R] (I:Ideal R)
    [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A][IsDomain A]
local notation "ℰ" => FieldOf A

theorem atlas (h:BoundaryBranches.Presentation A R ℰ I):
    ∃r:A,r≠0 ∧ ∀s,r∣s → s≠0 → ∃(_:Smooth (affine (Localization.Away s)).hom),
      ∀y,Fits (site R (principal s) I y).marking:=by
  obtain ⟨w,hw⟩:=BoundarySpreadUnion.spread I h
  have:=Algebra.FiniteType.isNoetherianRing ℂ R
  obtain ⟨d,hd,he⟩:=BoundarySpreading.clear A R
  have b:=unit (id:BoundarySpreading.Base A ℰ→_) (algebraMap A ℰ d)
    ((map_ne_zero_iff _ (BoundaryGeneric.incl (E:=ℰ))).mpr hd)
  obtain ⟨v,hv⟩:=b
  obtain ⟨r,hr,t⟩:=BoundaryGeneric.packet (A:=A) (w∪v)
  refine ⟨r,hr,fun s hs ht=>?_⟩
  obtain ⟨U⟩:=t s hs ht
  have:=U.flat
  have l:=injects U.U.f U.U.inj he (hv U.U (fun _ a=>U.contains (Finset.mem_union_right _ a)) _ (U.U.f.commutes d))
  obtain ⟨ι,i,_,_,⟨D⟩⟩:=hw U.U (fun _ a=>U.contains (Finset.mem_union_left _ a)) l
  have:=U.source
  have:=U.target
  let _:=i
  let _ :TopologicalSpace ι:=⊥
  let _ :DiscreteTopology ι:=⟨rfl⟩
  refine ⟨U.target,fun y=>?_⟩
  obtain ⟨x,rfl⟩:=BoundaryDescent.onto (specMap U.f) U.cover.onto y
  let z:=D.actual (principal s) (specMap U.f) U.diagram x
  have:=z.finite
  exact normalized z.probes z.birational z.reduced

def Holds (s:A):=∀z:Pt (Localization.Away s),At A R I (along (principal s) z)
def Open:Prop:=∃r:A,r≠0 ∧ ∀s,r∣s → s≠0 → Holds A R I s
local notation "Y" => T A R A
local notation "K" => mark A R A I
local notation "P" => support K
local notation "J" => retained Y K

theorem unmarked (v:Off ℰ (mark A R ℰ I)):Open A R I:=by
  have :Module.Flat A (FractionRing A):=IsLocalization.flat _ (nonZeroDivisors A)
  have :Module.Flat A ℰ:=Module.Flat.trans A (FractionRing A) ℰ
  have w:=BoundarySupport.reindex A R ℰ I A v
  have h:=BoundarySupport.obtain_data A Y ℰ K w
  obtain ⟨r,hr,t⟩:=atlas A P J h
  refine ⟨r,hr,fun s hs hn y=>?_⟩
  obtain ⟨u,z⟩:=t s hs hn
  have a:=descends (R:=Q R (along (principal s≫map A A) y)) (S:=Q P (along (principal s) y))
    (BoundaryIntrinsic.peel (A:=A) (principal s) I y) (z y)
  rw [BoundaryIntrinsic.marking] at a
  have e:map A A=𝟙 _:=Over.OverMorphism.ext (Spec.map_id _)
  rw [e,Category.comp_id] at a
  exact (fits _).mp a

end d84atlas

/-!
## Recovering rationality after removing the added isolated points
-/

section d84pass

open scoped Classical Schemes TensorProduct AffineRings AlgebraicGeometry
open Schemes (Point along affine cut specMap principal)
open DeligneRationalCurves (Points locus)
open MarkedScheme (atPt Pt)
open BoundarySpreading (injects large unit)
open BoundarySupport (Off support mark retained)
open BoundaryPointBranches (Good At add)
open BoundaryGeneric (FieldOf)
open BoundaryAffine (T site map)
open BoundaryAffine.Fiber (Q quot)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R] (I:Ideal R)
    [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A][IsDomain A]
local notation "ℰ" => FieldOf A

abbrev Generic:=Good ℰ (mark A R ℰ I)
theorem holds (v:Generic A R I):Open A R I:=by
  have :Module.Flat A (FractionRing A):=IsLocalization.flat _ (nonZeroDivisors A)
  have :Module.Flat A ℰ:=Module.Flat.trans A (FractionRing A) ℰ
  let J:=add A R ℰ I
  obtain ⟨d,hd,t⟩:=unmarked A R J (BoundaryPointBranches.remove A R ℰ I v)
  have a (v:ℰ):IsAlgebraic A v:=(IsFractionRing.isAlgebraic_iff A (FractionRing A) ℰ).mpr (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨r,hr,u⟩:=BoundaryPointLocus.extra A R ℰ a
  refine ⟨d*r,mul_ne_zero hd hr,fun s hs hn z=>?_⟩
  let x:=along (principal s) z
  have e:=u x (BoundaryPointSpread.nonzero ((dvd_mul_left ..).trans hs) z) I
  have y:Fits (BoundaryRecognition.mark R J x):=(fits _).mpr (t s ((dvd_mul_right ..).trans hs) hn z)
  exact (fits _).mp (y.restore ⟨_,rfl⟩ e.finite)

end d84pass

/-!
## Equivalence between the geometric generic and dense-open tests
-/

section d84rev

open scoped Classical Schemes TensorProduct AffineRings AlgebraicGeometry
open Schemes (Point along affine cut specMap principal)
open DeligneRationalCurves (Points locus)
open MarkedScheme (atPt Pt)
open BoundarySpreading (injects large unit)
open BoundarySupport (Off support mark retained)
open BoundaryPointBranches (Good At add)
open BoundaryGeneric (FieldOf)
open BoundaryAffine (T site map)
open BoundaryAffine.Fiber (Q quot)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R] (I:Ideal R)
    [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A][IsDomain A]
local notation "ℰ" => FieldOf A

theorem generic (r:A)(hr:r≠0)(t:Holds A R I r):Generic A R I:=by
  obtain ⟨z,a,b,h,e⟩:=BoundaryDimension.through R r hr {I}
  have v:=(t z).transfer a b h
  rw [e I (Finset.mem_singleton_self _),←BoundarySupport.right_eq] at v
  exact BoundaryPointBranches.of_reduce v

theorem criterion:Generic A R I ↔ ∃r:A,r≠0 ∧ Holds A R I r:=by
  constructor
  · intro h
    obtain ⟨r,hr,t⟩:=holds A R I h
    exact ⟨r,hr,t r dvd_rfl hr⟩
  rintro ⟨r,hr,h⟩
  exact generic A R I r hr h

def Claims:Prop:=∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R](I:Ideal R)
    [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A][IsDomain A],
    (Generic A R I ↔ ∃r:A,r≠0 ∧ Holds A R I r) ∧
    (Generic A R I → Open A R I)

theorem verified:Claims:=fun A R _ _ _ _ _ _ I _ _ _=>⟨criterion A R I,holds A R I⟩

end d84rev

end
end SharpPeriods.BoundaryRationalOpen
