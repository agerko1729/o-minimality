module

public import PeriodTransverseSpecialization.Horizontal

@[expose] public section

/-!
# Pulled-back flags are precisely the prescribed flags in relative cohomology
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## Restriction of a subbundle detected by its algebraic fibers
-/

section t9part

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
section localPart
variable {X : Schemes.Space} [Smooth X.hom] (M : X.left.Modules)
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (U : Op X) {x : Schemes.Point X} (hx : x ∈ Op.locus U)
open HodgeBundles HodgeComparison
variable (B : Part M)
include hx in
theorem annihilates (z : Module.End (Op.ring U) (Op.sections U M)) (hz : B.sections U ≤ z.ker)
    {v : Op.sections U M} (hv : sectionValue v x ∈ (Map.fiber B.i x).range) (b : Dual M x) : b.eval (z v)=0 := by
  obtain ⟨t,ht⟩ := dual_end M U hx z b
  obtain ⟨a,ha⟩ := hv
  have he : Map.dual B.i x t=0 := by
    refine detect_zero B.N U hx _ fun v => ?_
    rw [Map.eval,ht,show z (Map.app B.i _ v)=0 from hz ⟨v,rfl⟩,Dual.zero]
  have hr : a (Map.dual B.i x t)=t.eval v := LinearMap.congr_fun ha t
  rw [← ht,←hr,he,map_zero]

end localPart
open HodgeBundles HodgeComparison
open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
variable {M : X.left.Modules} {L : Y.left.Modules}
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree L] [SheafOfModules.IsFiniteType L]
  {F : Connection M} {G : Connection L} (e : ArithmeticPullback.Identifies F G id (Schemes.along f))
  {k : AlgebraicBundleInverse.Inverse f L ≅ M} (hk : AlgebraicBundleInverse.Matches f e k)
variable (H : Part L)
include hk in
theorem pull_part (v : Op.sections V L) :
    letI := moduleAt (M := M) f U V h
    sections f U V h k v ∈ (H.sections V).map (sections f U V h k) ↔
      ∀x∈Op.locus U,sectionValue v (Schemes.along f x) ∈ (Map.fiber H.i (Schemes.along f x)).range := by
  let _ := moduleAt (M := M) f U V h
  constructor
  · rintro ⟨w,hw,he⟩ x hx
    have hv : sectionValue w (Schemes.along f x) = sectionValue v (Schemes.along f x) := by
      refine LinearMap.ext fun b => ?_
      obtain ⟨a,rfl⟩ := (e.equiv x).surjective b
      change (e.equiv x a).eval w = (e.equiv x a).eval v
      rw [← evaluate f U V h e hk hx,← evaluate f U V h e hk hx,he]
    rw [← hv]
    exact (MixedComparison.sections_iff H w).mp hw _ (h hx)
  intro hv
  obtain ⟨s,hs⟩ := SpecializationSheaf.split H V
  let a := Map.app H.i V.val
  let z := a.comp s - LinearMap.id
  have hz : H.sections V ≤ z.ker := by
    rintro _ ⟨u,rfl⟩
    exact sub_eq_zero.mpr (congrArg a (hs u))
  have he : sections f U V h k (z v) = 0 := by
    refine RationalMorphism.separates _ _ fun x hx b => ?_
    rw [evaluate f U V h e hk hx,Dual.zero]
    exact annihilates L V (h hx) H z hz (hv x hx) _
  refine ⟨a (s v),⟨s v,rfl⟩,?_⟩
  change sections f U V h k (a (s v)-v)=0 at he
  rwa [map_sub,sub_eq_zero] at he

end t9part

/-!
## Pulled-back flags are precisely the prescribed flags in relative cohomology
-/

section t9period

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
open HodgeComparison HodgeBundles GeometricPeriods
variable {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
  (D : Image P) (E : Image Q) {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k)
def original (x : Schemes.Point X) (a : MixedComparison.V Q x) : MixedComparison.V P (Schemes.along f x) :=
  a.comp (C.toCycle x).symm.toLinearMap

def Tests (B : Part D.M) (w : Op.sections U E.M) :=
  ∀x∈Op.locus U, original f C x (E.identify.sectionClass w x) ∈ B.space D.identify (Schemes.along f x)

include hk
theorem matching : AlgebraicBundleInverse.Matches f (C.identifies D E) k := by
  intro W v
  have he := (AlgebraicBundleRestriction.agrees_iff C D E _ _).mp (hk _ _ le_rfl v)
  rwa [AlgebraicBundleInverse.at_top] at he

theorem agreement (v : Op.sections V D.M) (x : Schemes.Point X) (hx : x∈Op.locus U) :
    original f C x (E.identify.sectionClass (sections f U V h k v) x) = D.identify.sectionClass v (Schemes.along f x) := by
  refine LinearMap.ext fun b => ?_
  change E.period _ x ((C.toCycle x).symm b) = D.period v _ b
  have he := hk U.val V.val h v x hx ((C.toCycle x).symm b)
  exact he.trans (congrArg (D.period v _) ((C.toCycle x).apply_symm_apply b))

theorem fibers (hp : Surjective (ring f U V h)) (B : Part D.M) (w : Op.sections U E.M) :
    letI := moduleAt (M := E.M) f U V h
    w ∈ (B.sections V).map (sections f U V h k) ↔ Tests f U C D E B w := by
  let _ := moduleAt (M := E.M) f U V h
  have hm := matching f C D E hk
  obtain ⟨v,rfl⟩ := sections_onto f U V h _ hm hp w
  rw [pull_part f U V h _ hm]
  unfold Tests
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [agreement f U V h C D E hk v x hx]
  let a := (D.identify.toDR (Schemes.along f x)).symm
  exact ⟨fun ⟨z,hz⟩ => ⟨z,congrArg a hz⟩,fun ⟨z,hz⟩ => ⟨z,a.injective hz⟩⟩

omit hk in
theorem matched (B : Part D.M) (A : Part E.M)
    (e : ∀x∈Op.locus U,∀a,original f C x a∈B.space D.identify (Schemes.along f x) ↔ a∈A.space E.identify x)
    (w : Op.sections U E.M) : Tests f U C D E B w ↔ w∈A.sections U := by
  rw [Part.sections,MixedComparison.flag_iff]
  exact forall_congr' fun x => forall_congr' fun hx => e x hx _

end t9period

end
end SharpPeriods.TransverseSpecialization
