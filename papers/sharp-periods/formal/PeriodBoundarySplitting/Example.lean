module

public import PeriodBoundarySplitting.Labels

@[expose] public section

/-!
# Infinite-order Betti monodromy in the singular family
-/

namespace SharpPeriods.BoundarySplitting

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## One family with both split and nonsplit singular fibers
-/

section d35ex

open AlgebraicGeometry DeligneKummer
open scoped Classical AlgebraicGeometry Schemes
open Schemes (affine specMap)
open MarkedScheme (Pt atPt)
open DeligneLineExtension (Torsion)
namespace Example

def base : Poles ℂ 2:=⟨![0,1],by intro i j h;fin_cases i <;> fin_cases j <;>simp_all⟩
abbrev B:=base.Ring
instance smooth : Smooth (affine B).hom:=by
  let _:=base.smooth
  exact GeometricDirect.affine_smooth

def pole : Poles B 1:=⟨![0],fun i j h=>(h (Subsingleton.elim i j)).elim⟩
theorem nonzero : IsUnit base.t:=by
  have h:=base.unit 0
  change IsUnit (base.t-base.c 0) at h
  rwa [map_zero,sub_zero] at h
theorem avoids : IsUnit (base.t-1):=by
  have h:=base.unit 1
  change IsUnit (base.t-base.c 1) at h
  rwa [map_one] at h

def marks : Marks pole 1 where
  b:=![1,base.t]
  distinct := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · simpa using avoids.neg
    · exact avoids
    · exact (h rfl).elim
  avoids:=by
    intro i j
    fin_cases i;fin_cases j
    · change IsUnit (1-0:B)
      simp
    · change IsUnit (base.t-0)
      simpa using nonzero

abbrev identify:Fin 2→Unit:=fun _=>()
abbrev Q:=BoundaryFamily.pair marks identify ∅
abbrev T:=BoundaryFamily.system marks identify ∅
abbrev splits (x:Pt B):=RationalHodge.Rational (Q.lattice.carrier x) (T.G 1 x)
def point (z:ℂ)(hz:z≠0)(hu:z≠1):Pt B:=specMap (DeligneLineBetti.atPoint base ⟨z,by
  intro i;fin_cases i
  · exact hz
  exact hu⟩)

theorem param (z:ℂ)(hz:z≠0)(hu:z≠1) : atPt (point z hz hu) base.t=z:=by
  rw [point,MarkedScheme.spec,DeligneLineBetti.at_t]
theorem value (x:Pt B) : splits x ↔ Torsion (atPt x base.t):=by
  refine (pinched marks identify ∅ x).trans ?_
  constructor
  · intro h
    have e:=h 0 1 (.inl rfl) 0
    change Torsion ((atPt x base.t-atPt x 0)/(atPt x 1-atPt x 0)) at e
    simpa using e
  rintro ⟨k,hk,e⟩ i j _ v
  have h (a:Fin 2): (atPt x (marks.b a)-atPt x (pole.a v))^k=1:=by
    fin_cases v; fin_cases a
    · change (atPt x 1-atPt x 0)^k=1
      simp
    change (atPt x base.t-atPt x 0)^k=1
    simpa using e
  exact ⟨k,hk,by rw [div_pow,h,h,div_one]⟩

theorem not_split : ¬ splits (point 2 (by norm_num) (by norm_num)):=by
  rw [value,param,←DeligneLineExtension.value _ (by norm_num) (by norm_num)]
  exact DeligneLineExtension.two
theorem yes_split : splits (point (-1) (by norm_num) (by norm_num)):=by
  rw [value,param]
  exact ⟨2,by decide,by norm_num⟩
theorem singular (x:Pt B) : ¬Algebra.FormallySmooth ℂ (BoundaryFamily.R marks identify x):=by
  intro h
  exact (by decide:(0:Fin 2)≠1) ((BoundaryFamily.smooth_iff _ _ _).mp h rfl)
end Example

end d35ex

/-!
## Infinite-order Betti monodromy in the singular family
-/

section d35motion

open AlgebraicGeometry DeligneKummer
open scoped Classical AlgebraicGeometry Schemes
open Schemes (affine specMap)
open MarkedScheme (Pt atPt)
open DeligneLineExtension (Torsion)
namespace Example

open RelativeBetti.Monodromy (forms left punctured parameter translate)
open MarkedScheme (model)
open PuncturePeriods (turn turn_ne)
abbrev q:=BoundaryFamily.cover marks identify ∅
abbrev A:=model marks
abbrev f:=BoundaryCurves.map marks _ _ q

theorem move {x y:Pt B}(γ:Path x y)(v:A.V x) :
    forms Q γ (q.field 1 x v)=q.field 1 y (A.move γ v):=by
  have a:= (f.move γ (MarkedScheme.read marks x v)).symm
  refine (congrArg (forms Q γ) (BoundaryCurves.value marks _ _ q x v).symm).trans (a.trans ?_)
  exact (congrArg (f.field y) (MarkedScheme.natural marks γ v)).trans (BoundaryCurves.value marks _ _ q y _)

def part (z:punctured 0) : MarkedLine.Line base.a:=⟨z.val,by
  intro i;fin_cases i
  · exact z.property.1
  intro h
  have t:=z.property.2
  change z.val=1 at h
  rw [h,norm_one,Real.exp_zero] at t
  exact lt_irrefl _ t⟩

def disc : C(punctured 0,Pt B):=⟨DeligneNormalizedLine.homeomorph base ∘ part,
  (DeligneNormalizedLine.homeomorph base).continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem ratio (z:punctured 0) : A.ratio 0 0 (disc z)=z.val:=by
  change (atPt (disc z) base.t-atPt (disc z) 0)/(atPt (disc z) 1-atPt (disc z) 0)=_
  rw [map_zero,map_one,sub_zero,sub_zero,div_one]
  change atPt (specMap (DeligneLineBetti.atPoint base (part z))) base.t=_
  rw [MarkedScheme.spec,DeligneLineBetti.at_t];rfl

variable (z:left 0)
abbrev center:=disc (parameter 0 z)
abbrev γ:=(AdmissibleBetti.turn z).map disc.continuous
theorem winds : A.period (γ z) 0 0=turn:=by
  obtain ⟨l,h⟩:=AdmissibleBetti.turns disc z
  let a:PathCocycles.Arc ℂ:=⟨fun t=>(l t).val,continuous_subtype_val.comp l.continuous⟩
  have h' (s) : Complex.exp (a s)=A.ratio 0 0 ((γ z) s):=by
    rw [show γ z s=disc (parameter 0 (l s)) from h s,ratio]
    rfl
  rw [A.log_of_path (γ z) 0 0 a h']
  change (l 1).val-(l 0).val=_
  rw [l.source,l.target]
  exact add_sub_cancel_left _ _

abbrev v:MixedComparison.V Q (center z):=q.field 1 _ (MarkedLine.omega (A.distinct (center z)) 0)
abbrev w:MixedComparison.V Q (center z):=q.field 1 _ (MarkedMotion.shift A (center z) (A.period (γ z) 0))
theorem transport : forms Q (γ z) (v z)=v z-w z ∧ forms Q (γ z) (w z)=w z:=by
  constructor
  · exact (move _ _).trans ((congrArg (q.field 1 (center z)) (A.transport (γ z) 0)).trans (map_sub _ _ _))
  exact (move _ _).trans (congrArg (q.field 1 (center z)) (A.shift_along (γ z) 1 (γ z).target _))

theorem visible : w z≠0:=by
  let x:=center z
  let s:=MarkedLine.cuts (A.distinct x)
  let p:=s.arc (.inl 0)
  have e:Tie q x 0 1:=.inl ((equal marks identify ∅ x 0 1).mpr rfl)
  have hp:Allowed q x p:=tied q x p e (s.rays 0).source (s.rays 0).target
  let u:=MarkedMotion.shift A x (A.period (γ z) 0)
  have h:w z (inc (Q.space.pair x) 1 (through q x p hp))=u (s.cycle ℂ (.inl 0)):=integral q x p (s.returns _) hp u
  have hv:=MarkedMotion.shift_ray A x (A.period (γ z) 0) s 0
  rw [s.betti_apply,winds] at hv
  intro a
  rw [a] at h
  exact turn_ne (hv.symm.trans h.symm)

theorem powers (k:ℕ) : ((AdmissibleBetti.TC Q (γ z))^k) (v z)=v z-(k:ℂ) • w z:=by
  induction k with
  | zero=> simp
  | succ k ih=>
    rw [pow_succ',Module.End.mul_apply,ih,map_sub,map_smul]
    change forms Q (γ z) (v z)-(k:ℂ) • forms Q (γ z) (w z)=_
    rw [(transport z).1,(transport z).2,Nat.cast_succ,add_smul,one_smul]
    abel
theorem infinite (k:ℕ)(hk:0<k) : (AdmissibleBetti.TC Q (γ z))^k≠1:=by
  intro h
  have e:=powers z k
  rw [h,Module.End.one_apply] at e
  exact smul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (visible z) (sub_eq_self.mp e.symm)

end Example

end d35motion

end
end SharpPeriods.BoundarySplitting
