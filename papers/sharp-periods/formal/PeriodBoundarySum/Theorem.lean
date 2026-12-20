module

public import PeriodBoundarySum.Two

@[expose] public section

/-!
# Admissible mixed variations from sums of marked systems
-/

namespace SharpPeriods.BoundarySum

open Set Function Filter Topology Matrix AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Joint integral quotients of two-grade systems
-/

section d49join

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open AdmissibleBetti (Filtration Weights)
open TateVariation (Bounded)
variable {ι:Type}{A:ι→Pair S}(f:∀i,Map (A i) Q)

open MarkedVariation (a)
open MarkedWeights (centers)

variable [Fintype ι](t:∀i,Data (A i))

abbrev lo:=join f (fun i=>(t i).low)
abbrev hi:=join f (fun i=>(t i).high)
abbrev W:=fun i=>filtration (t i).low

structure Projects:Prop where
  integral:∀i,(f i).Integral
  onto:Onto f
  lower:Lower f (fun i=>(t i).low)

variable {f t}(q:Projects f t)
namespace Projects
include q
theorem weights_eq:weight f (W t)=filtration (lo f t):=by
  funext x j
  fin_cases j
  · exact congrFun (bot f) x
  · rfl
  exact congrFun q.onto x

def data:Data Q:=by
  let w:=weights f (fun i=>(t i).w) (by intro i j h;fin_cases i<;>fin_cases j<;>simp [centers] at *)
    q.integral q.onto
  have hb:=bounded f _ w (fun i=>(t i).b)
  have hd:∃v:Weights (filtration (lo f t)) centers,Bounded v:=by rw [←q.weights_eq];exact ⟨w,hb⟩
  exact ⟨lo f t,hi f t,hd.choose,hd.choose_spec,complementary _ _ _ (fun i=>(t i).pair) q.onto q.lower⟩

theorem spans:BoundarySpan.Spans f (fun i=>(t i).system) q.data.system:=by
  refine ⟨?_,fun j p=>?_⟩
  · funext x
    rw [iSup_apply];exact congrFun q.onto x
  fin_cases j
  · exact .inr (.inl bot_le)
  · by_cases h:p≤0
    · exact .inr (.inl (fun x=>le_top.trans_eq (ite_eq_left h).symm))
    by_cases e:p=1
    · subst p
      refine .inr (.inr fun i=>⟨1,1,fun x=>?_,fun x=>?_,funext fun x=>?_⟩)
      · exact le_iSup (fun b=>(f b).sub (t b).high x) i
      · exact le_iSup (fun b=>(f b).sub (t b).low x) i
      exact ((t i).pair x).symm.sup_eq_top
    left
    intro x
    change hod _ p x≤_
    rw [hod,ite_eq_right h,ite_eq_right e]
    exact bot_le
  exact .inl le_top

theorem admissible {d:ι→ℤ}{s:ℤ}(D:∀i,PerversePeriods.Realization (A i) (d i))
    (E:PerversePeriods.Realization Q s)
    (h:∀i,MixedFlags.Accepted (t i).system (D i) ∧ BoundaryMixed.MeromorphicTest (t i).system (D i)):
    MixedFlags.Accepted q.data.system E ∧ BoundaryMixed.Both q.data.system E:=by
  have ha:=q.data.accepted E (generated f D E (fun i=>(t i).high) (fun i=>(h i).1.filtered.step 1))
  exact ⟨ha,q.data.tests E (BoundarySpan.all f _ _ D E q.spans (fun i=>(h i).1) ha (fun i=>(h i).2))⟩
end Projects

end d49join

/-!
## Moving marked lines giving admissible weights zero and two
-/

section d49line

open scoped Classical AlgebraicGeometry Schemes
open DeligneKummer (Marks Poles)
open Schemes (affine Point)
open BoundaryProjection (Map)
open AdmissibleGraded (level)
open MarkedWeights (centers)
open BoundaryMixed (weights Both)
variable {B:Type}[CommRing B][Algebra ℂ B]

structure Line (B:Type)[CommRing B][Algebra ℂ B] where
  n:ℕ
  m:ℕ
  P:Poles B n
  M:Marks P m

namespace Line
variable (L:Line B)[Smooth (affine B).hom]
abbrev pair:=MarkedScheme.pair L.M
def data:Data L.pair:=
  ⟨MarkedScheme.bottom L.M,MarkedScheme.upper L.M,MarkedScheme.weights L.M,
    MarkedVariation.bounded L.M,MarkedVariation.complementary L.M⟩

theorem tests {d:ℤ}(D:PerversePeriods.Realization L.pair d):
    MixedFlags.Accepted L.data.system D ∧ BoundaryMixed.MeromorphicTest L.data.system D:=by
  obtain ⟨h,b⟩:=MarkedAdmissibility.admissible L.M D
  exact ⟨h,fun r f hf=>(b r f hf).1⟩
end Line

variable [Smooth (affine B).hom]{Q:Pair (affine B)}{ι:Type}[Fintype ι]
  (L:ι→Line B)(f:∀i,Map (L i).pair Q)
abbrev Input:=Projects f (fun i=>(L i).data)

namespace Input
variable {L f}(q:Input L f)
abbrev system:=q.data.system

theorem tests {s:ℤ}(E:PerversePeriods.Realization Q s):MixedFlags.Accepted q.system E ∧ Both q.system E:=
  q.admissible (fun i=>PerversePeriods.canonical (L i).pair s) E (fun i=>(L i).tests _)

theorem hodge (x:Point (affine B))(p:ℤ):
    (⨆i,((MarkedVariation.mixed (L i).M x 0).F p).map ((f i).field x))=q.system.G p x:=by
  simp_rw [MarkedVariation.hodge]
  change (⨆i,Submodule.map _ (hod _ p x))=hod _ p x
  by_cases h:p≤0
  · simp only [hod,ite_eq_left h]
    exact congrFun q.onto x
  by_cases v:p=1
  · subst p
    rfl
  simp only [hod,ite_eq_right h,ite_eq_right v,Submodule.map_bot,iSup_bot]

theorem weight (x:Point (affine B))(p:ℤ):
    (⨆i,((MarkedVariation.mixed (L i).M x 0).W p).map ((f i).field x))=
    level (BoundaryMixed.weights q.system x) centers p:=by
  simp_rw [MarkedVariation.weights]
  have he:BoundaryMixed.weights q.system x=BoundarySum.weight f (W (fun i=>(L i).data)) x:=
    congrFun q.weights_eq.symm x
  rw [he]
  unfold level
  simp_rw [Submodule.map_iSup]
  rw [iSup_comm]
  exact iSup_congr fun _=>iSup_comm
end Input

end d49line

/-!
## Admissible mixed variations from sums of marked systems
-/

section d49cert

open scoped Classical AlgebraicGeometry Schemes
open DeligneKummer (Marks Poles)
open Schemes (affine Point)
open BoundaryProjection (Map)
open AdmissibleGraded (level)
open MarkedWeights (centers)
open BoundaryMixed (weights Both)
variable {B:Type}[CommRing B][Algebra ℂ B]

structure Claims:Prop where
  quotient:∀(S:Schemes.Space)[Smooth S.hom](Q:Pair S)
    (ι:Type)[Fintype ι](A:ι→Pair S)(f:∀i,Map (A i) Q)(t:∀i,Data (A i))(q:Projects f t)
    (d:ι→ℤ)(s:ℤ)(D:∀i,PerversePeriods.Realization (A i) (d i))(E:PerversePeriods.Realization Q s),
    (∀i,MixedFlags.Accepted (t i).system (D i) ∧ BoundaryMixed.MeromorphicTest (t i).system (D i)) →
    MixedFlags.Accepted q.data.system E ∧ Both q.data.system E
  lines:∀(B:Type)[CommRing B][Algebra ℂ B][Smooth (affine B).hom](Q:Pair (affine B))
    (ι:Type)[Fintype ι](L:ι→Line B)(f:∀i,Map (L i).pair Q)(q:Input L f),
    (∀s (E:PerversePeriods.Realization Q s),MixedFlags.Accepted q.system E ∧ Both q.system E) ∧
    ∀x p,(⨆i,((MarkedVariation.mixed (L i).M x 0).F p).map ((f i).field x))=q.system.G p x ∧
      (⨆i,((MarkedVariation.mixed (L i).M x 0).W p).map ((f i).field x))=
        level (BoundaryMixed.weights q.system x) centers p

theorem verified:Claims:=by
  constructor
  · intro S _ Q ι _ A f t q d s D E
    exact q.admissible D E
  intro B _ _ _ Q ι _ L f q
  exact ⟨fun _ E=>q.tests E,fun x p=>⟨q.hodge x p,q.weight x p⟩⟩

end d49cert

end
end SharpPeriods.BoundarySum
