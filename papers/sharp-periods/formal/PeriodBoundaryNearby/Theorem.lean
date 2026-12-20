module

public import PeriodBoundaryNearby.Transport

@[expose] public section

/-!
# The two curve tests on the intrinsic V-graded pieces
-/

namespace SharpPeriods.BoundaryNearby

open Set Function Filter Topology

set_option autoImplicit false

noncomputable section

/-!
## Compatibility and uniqueness on every rational specialization grade
-/

section d17all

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

abbrev RelativeAt (α:ℚ) (M:ℤ→Submodule ℂ (Gr (matrix D J a) α)) :=
  Relative (monodromy D J a α) (WG (flagW T D J a) α) (centers T) M
def Graded (α:ℚ) :=
  (∀i p,BoundaryEigen.Compatible (matrix D J a) α (flagF T D J a p) (flagW T D J a i)) ∧
  ∃!M,RelativeAt T D J a α M
def ChainAt (α:ℚ) := Chain (monodromy D J a α) (WG (flagW T D J a) α) (centers T)
include h
theorem weight_grade (α:ℚ) : ChainAt T D J a α ∧ (GoodN T D J a→∃!M,RelativeAt T D J a α M) := by
  obtain ⟨G,rfl⟩ := models a
  obtain ⟨c,hw,⟨Y⟩⟩ := ((CurveTest.small G.analytic).and (BoundaryRegular.solutions G J.t (J.matrix D.image.F))).exists
  let A:BoundaryTransport.Tube J.ring c := ⟨G,hw⟩
  obtain ⟨e,he,hM⟩ := (BoundaryRegular.logarithmic G (BoundaryMixed.rational D J) Y).2
  let _ : NeZero e := ⟨he⟩
  obtain ⟨Q⟩ := BoundaryRegular.unipotent G (BoundaryMixed.rational D J) Y (NeZero.pos e) hM
  obtain ⟨hc,hn,_⟩ := comparison T D h J A Y Q
  have hi := chain e (nil D J A Y Q) _ _ hc α
  exact ⟨hi,fun hu=>(unique hi (BoundaryV.nilpotent _ _)).mp
    (all _ _ _ _ hc hn ((pieces _ _ _ _ hc hn).mpr hu) α)⟩

theorem every (v:Passes T D J a) (α:ℚ) : Graded T D J a α :=
  ⟨(BoundaryEigen.all_grades (regular D J a) (BoundaryMixed.all_flags T D J h a)).mp v.1 α,
    (weight_grade T D h J a α).2 v.2⟩
theorem criterion : Passes T D J a ↔ ∀α∈Ioc (0:ℚ) 1,Graded T D J a α :=
  ⟨fun v α _=>every T D h J a v α,fun g=>⟨fun α ha=>(g α ha).1,fun α ha=>(g α ha).2.exists⟩⟩
theorem entire : Passes T D J a ↔ ∀α,Graded T D J a α :=
  ⟨every T D h J a,fun v=>(criterion T D h J a).mpr (fun α _=>v α)⟩

theorem finite {e:ℕ}[NeZero e] {L:Submodule O (Fin J.r→K)}
    (he:BoundaryPull.Nil ((BoundaryCyclic.cover e).apply (matrix D J a)) L) :
    Passes T D J a ↔ ∀i:Fin e,Graded T D J a (index e (BoundaryEigen.rep e i)) := by
  refine ⟨fun v _=>every T D h J a v _,fun v=>(criterion T D h J a).mpr ?_⟩
  intro α ha
  rcases BoundaryEigen.gap e he α with ⟨j,rfl⟩|ht
  · have hh : (-(e:ℤ)<j ∧ j≤0) := by
      change 0<1+(j:ℚ)/e ∧ 1+(j:ℚ)/e≤1 at ha
      have hq : (-1:ℚ)<(j:ℚ)/e ∧ (j:ℚ)/e≤0 := by constructor <;> linarith [ha.1,ha.2]
      rw [lt_div_iff₀ BoundaryV.positive,div_le_iff₀ BoundaryV.positive,neg_one_mul,zero_mul] at hq
      exact_mod_cast hq
    let i:Fin e := ⟨(j+e-1).toNat,by omega⟩
    have hx : BoundaryEigen.rep e i.val=j := by dsimp [BoundaryEigen.rep,i];omega
    exact hx ▸ v i
  let _ := ht
  exact ⟨fun _ _=>Subsingleton.elim _ _,(unique (weight_grade T D h J a α).1 (BoundaryV.nilpotent _ _)).mp
    (zero_dimension (BoundaryMixed.centers_mono T)).2⟩

end d17all

/-!
## The weighted logarithm of the actual loop on each V-grade
-/

section d17result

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

structure Comparison : Prop where
  injective : Injective (atZero D J G Y Q j)
  flags : ∀(B:HodgeWeights.Flag P) (v:Gr A α),
    atZero D J G Y Q j v∈limit D J G.toGerm Q B ↔ v∈induced A α (BoundaryMixed.generic D.image J G.toGerm.germ B)
  operator : ∀v,(e:ℂ)⁻¹ • Q.B.vecMulLinear (atZero D J G Y Q j v)=
    atZero D J G Y Q j (monodromy D J G.toGerm.germ α v)
  betti : ∀(z:ℂ)(a':Path z (z+1))(ha:upper a'),∃u:Gr A α→ₗ[ℂ]MixedComparison.V P ((BoundaryTransport.pull D J G Y).p z),
    u=atBetti D J G Y Q j ∧ Injective u ∧
    (∀v,AdmissibleBetti.NC P (loop D J G Y a' ha) (u v)=(-Exponential.turn) • u (monodromy D J G.toGerm.germ α v)) ∧
    (∀i v,u v∈BoundaryMixed.weights T _ i ↔ v∈WG W α i) ∧
    (AdmissibleBetti.C2 (loop D J G Y a' ha) (BoundaryMixed.weights T) (centers T) → ∀p v,
      u v∈AdmissibleBetti.MC (loop D J G Y a' ha) (BoundaryMixed.weights T) (centers T) p ↔
        v∈candidate (monodromy D J G.toGerm.germ α) (WG W α) (centers T) p)

include h in
theorem compares : Comparison T D J G Y Q j :=
  ⟨injective D J G Y Q j,step D J G Y Q j,scaled D J G Y Q j,fun z a ha=>
    ⟨_,rfl,(H D J G Y z).injective.comp (injective D J G Y Q j),log D J G Y Q j a ha,
      weight_betti T D h J G Y Q j (a.source ▸ ha 0),relative_betti T D h J G Y Q j a ha⟩⟩

end d17result

/-!
## The two curve tests on the intrinsic V-graded pieces
-/

section d17cert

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

def GradedTest := ∀(J:Chart D.image.M)(b:ℝ)(γ:CurveTest.Arc J.ring b),∀α∈Ioc (0:ℚ) 1,Graded T D J γ.germ α

structure Result : Prop where
  one : ∀(b:ℝ)(f:C(punctured b,Schemes.Point X))(J:Chart D.image.M)(G:Germ J.ring),Near f J.U G →
    (BoundaryMixed.C1 T D f ↔ GoodF T D J G.germ) ∧ (BoundaryMixed.C2 T f ↔ GoodN T D J G.germ)
  general : BoundaryMixed.Both T D ↔ ∀(J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K),Passes T D J a
  algebraic : BoundaryMixed.Both T D ↔ GradedTest T D
  graded : ∀(J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K),
    (∀α:ℚ,ChainAt T D J a α ∧ BoundaryV.Result (regular D J a) α ∧
      ∀p,MapsTo (monodromy D J a α) (IV D J a α (flagF T D J a (p+1))) (IV D J a α (flagF T D J a p))) ∧
    (Passes T D J a ↔ ∀α,Graded T D J a α) ∧
    (∀(e:ℕ)[NeZero e](L:Submodule O (Fin J.r→K)),BoundaryPull.Nil ((BoundaryCyclic.cover e).apply (matrix D J a)) L →
      (Passes T D J a ↔ ∀i:Fin e,Graded T D J a (index e (BoundaryEigen.rep e i))))
  comparison : ∀(J:Chart D.image.M)(c:ℝ)(G:BoundaryTransport.Tube J.ring c)(Y:Solution D J G.toGerm c)
    (e:ℕ)[NeZero e](he:0<e)(Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})(j:ℤ),
    Comparison T D J G Y Q j

include h in
theorem result : Result T D := by
  refine ⟨fun _ f J G=>disc T D h J G f,universal T D h,?_,?_,fun J _ G Y _ _ _ Q j=>compares T D h J G Y Q j⟩
  · exact (test T D h).trans (forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun _=>criterion T D h _ _)
  intro J a
  exact ⟨fun α=>⟨(weight_grade T D h J a α).1,BoundaryV.result _ _,hodge T D h J a α⟩,
    entire T D h J a,fun _ _ _=>finite T D h J a⟩

def Claims : Prop := ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D E:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ), (∀T:MixedFlags.System P l k,MixedFlags.Accepted T D → Result T D ∧
      ∀I,BoundaryExtension.Window I→0∈I→(BoundaryExtension.Tests T E I ↔ GradedTest T D)) ∧
    ∀Y:PerverseMorphisms.Flags D l k,Result (MixedLanguage.extract D Y) D

theorem verified : Claims := by
  intro X _ P d D E l k
  refine ⟨fun T h=>⟨result T D h,?_⟩,fun Y=>result _ D (MixedLanguage.accept D Y)⟩
  intro I hi h0
  have he := (MixedLanguage.equivalent T D E).mp h
  rw [BoundaryExtension.both T E he hi h0,BoundaryInvariance.both T he h,(result T D h).algebraic]

end d17cert

end
end SharpPeriods.BoundaryNearby
