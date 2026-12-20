module

public import PeriodBoundaryCycles.Betti

@[expose] public section

/-!
# A rank-bounded comparison between the nearby connection and Betti spaces
-/

namespace SharpPeriods.BoundaryCycles

open Set Function Filter Topology Matrix

set_option autoImplicit false

noncomputable section

/-!
## Nilpotence bounded by the rank of the ambient realization
-/

section d18nil

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

variable (G:BoundaryTransport.Tube J.ring c) (Y:Solution D J G.toGerm c)
  {e:ℕ}[NeZero e] {he:0<e} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
local notation "A" => matrix D J (Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "W" => flagW T D J (Germ.germ (BoundaryTransport.Tube.toGerm G))

open BoundaryTransport (H loop)
variable (j:ℤ) {z:ℂ} (a':Path z (z+1)) (ha:upper a')
local notation "α" => index e j

open BoundaryNearby (atZero atBetti nil)
open BoundaryConnection (part)

include Q in
theorem rank_nil : BoundaryNearby.monodromy D J G.toGerm.germ α ^ J.r =0 := by
  have hn := BoundaryTransport.ramified D J G Y Q
  have ht := Q.unipotent BoundaryLattice.zero_separate (mem_singleton _) hn
  have hb : Q.B^J.r=0 := by rw [ht];exact BoundaryDisc.nil hn
  let f := atZero D J G Y Q j
  let N := BoundaryNearby.monodromy D J G.toGerm.germ α
  let L : Module.End ℂ (Fin J.r→ℂ) := (e:ℂ)⁻¹ • Q.B.vecMulLinear
  have hl : L^J.r=0 := by
    unfold L
    rw [smul_pow,BoundaryTransport.vec_pow,hb,show (0:BoundaryLattice.Sq ℂ J.r).vecMulLinear=0 from
      LinearMap.ext fun x=>vecMul_zero x,smul_zero]
  have hx (x) : L (f x)=f (N x) := BoundaryNearby.scaled D J G Y Q j x
  refine LinearMap.ext fun x=>(BoundaryNearby.injective D J G Y Q j) ?_
  change f ((N^J.r) x)=f 0
  have hy := RelativeMonodromy.commute N L f.toAddMonoidHom hx J.r x
  rw [hl,LinearMap.zero_apply] at hy
  exact hy.symm.trans (map_zero f).symm

end d18nil

/-!
## Testing a bounded list of algebraic subspaces on any arc
-/

section d18test

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

open BoundaryNearby (monodromy centers WG Graded Passes)
theorem bound (α:ℚ) : monodromy D J a α ^ J.r=0 := by
  obtain ⟨G,rfl⟩ := models a
  obtain ⟨c,hw,⟨Y⟩⟩ := ((CurveTest.small G.analytic).and (BoundaryRegular.solutions G J.t (J.matrix D.image.F))).exists
  let A:BoundaryTransport.Tube J.ring c := ⟨G,hw⟩
  let _ : NeZero (exponent J.r) := ⟨(positive J.r).ne'⟩
  obtain ⟨Q⟩ := BoundaryRegular.unipotent G (BoundaryMixed.rational D J) Y (positive J.r)
    ⟨J.r,BoundaryTransport.uniform_bound D J A Y⟩
  rcases BoundaryEigen.gap _ (BoundaryNearby.nil D J A Y Q) α with ⟨j,rfl⟩|hg
  · exact rank_nil D J A Y Q j
  let _ : Subsingleton (Gr (matrix D J G.germ) α) := hg
  exact LinearMap.ext fun _=>Subsingleton.elim _ _

def At (α:ℚ) :=
  (∀i,∀p∈BoundaryTesting.slots T,BoundaryEigen.Compatible (matrix D J a) α (flagF T D J a p) (flagW T D J a i)) ∧
  AdmissibleWeights.Passes (monodromy D J a α) (WG (flagW T D J a) α) (centers T) J.r

def Test := ∀i:Fin (exponent J.r),At T D J a (index (exponent J.r) (BoundaryEigen.rep (exponent J.r) i))
def Arcs := ∀(J:Chart D.image.M)(b:ℝ)(γ:CurveTest.Arc J.ring b),Test T D J γ.germ

include h
theorem step (α:ℚ) : Graded T D J a α ↔ At T D J a α := by
  have hi := (BoundaryNearby.weight_grade T D h J a α).1
  have hn := bound D J a α
  constructor
  · rintro ⟨ht,M,hM,_⟩
    exact ⟨fun i p _=>ht i p,((AdmissibleWeights.exact_formula hi hn _).mp hM).1⟩
  rintro ⟨hg,hm⟩
  refine ⟨fun i p=>?_,(BoundaryNearby.unique hi ⟨_,hn⟩).mp ⟨_,(AdmissibleWeights.exact_formula hi hn _).mpr ⟨hm,rfl⟩⟩⟩
  obtain ⟨q,hq,he⟩ := BoundaryTesting.slot T D h p
  rw [show flagF T D J a p=flagF T D J a q from congrArg (BoundaryMixed.generic D.image J a) he]
  exact hg i q hq

theorem finite : Passes T D J a ↔ Test T D J a :=
  (indices T D h J a).trans (forall_congr' fun _=>step T D h J a _)
theorem detect : BoundaryMixed.Both T D ↔ Arcs T D :=
  (BoundaryNearby.test T D h).trans (forall_congr' fun J=>forall_congr' fun _=>forall_congr' fun _=>finite T D h J _)

end d18test

/-!
## A rank-bounded comparison between the nearby connection and Betti spaces
-/

section d18cert

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

structure Result : Prop where
  test : BoundaryMixed.Both T D ↔ Arcs T D
  germ : ∀(J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K),
    (BoundaryNearby.Passes T D J a ↔ Test T D J a) ∧
    (∃L:Submodule O (Fin J.r→K),
      BoundaryPull.Nil ((BoundaryPull.power (exponent J.r) (positive J.r)).apply (matrix D J a)) L) ∧
    (∀α,BoundaryNearby.monodromy D J a α ^ J.r=0)
  geometric : ∀(J:Chart D.image.M)(c:ℝ)(G:BoundaryTransport.Tube J.ring c)(Y:Solution D J G.toGerm c)
    (e:ℕ)[NeZero e](he:0<e)(Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
    (z:ℂ)(γ:Path z (z+1))(hγ:upper γ),
    (∀j:ℤ,HSpace D J G Y Q j=Z D J G Y Q (index e j) ∧ HSpace D J G Y Q j=ZG D J G Y (index e j) ∧
      Identification T D J G Y Q γ hγ (index e j) (identifies D J G Y Q j γ hγ)) ∧
    ∀α∈Ioc (0:ℚ) 1,∃u:Gr (matrix D J G.toGerm.germ) α≃ₗ[ℂ]nearby D J G Y γ hγ α,
      Identification T D J G Y Q γ hγ α u

include h in
theorem result : Result T D :=
  ⟨detect T D h,fun J a=>⟨finite T D h J a,uniform D J a,bound D J a⟩,
    fun J _ G Y _ _ _ Q _ γ hγ=>⟨fun j=>
      ⟨exact_finite D J G Y Q j,exact_space D J G Y Q j,identified T D h J G Y Q j γ hγ⟩,
      comparison T D h J G Y Q γ hγ⟩⟩

def Claims : Prop := ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D E:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ), (∀T:MixedFlags.System P l k,MixedFlags.Accepted T D → Result T D ∧
      ∀I,BoundaryExtension.Window I→0∈I→(BoundaryExtension.Tests T E I ↔ Arcs T D)) ∧
    ∀Y:PerverseMorphisms.Flags D l k,Result (MixedLanguage.extract D Y) D

theorem verified : Claims := by
  intro X _ P d D E l k
  refine ⟨fun T h=>⟨result T D h,?_⟩,fun Y=>result _ D (MixedLanguage.accept D Y)⟩
  intro I hi h0
  have he := (MixedLanguage.equivalent T D E).mp h
  rw [BoundaryExtension.both T E he hi h0,BoundaryInvariance.both T he h,detect T D h]

end d18cert

end
end SharpPeriods.BoundaryCycles
