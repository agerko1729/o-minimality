module

public import PeriodPurePrincipal.Transition

@[expose] public section

/-! # Local lifts with prescribed residue and regular Čech difference -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PurePrincipal
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureResidueLift PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable {B:Type}[CommRing B][Algebra ℂ B] {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B}
    (D:PureDuo.Two X f g) {x:Point X}

def Lifts (v:Values X)(η:F B):=∃s t,Agrees D s t η ∧ Supports A D.l (s.values A h) v ∧ Supports A D.r (t.values A h) v

variable {A h D} {η η':F B}{v v':Values X}

theorem Lifts.swap (p:Lifts A h (flip D) v η):Lifts A h D v (-η):=by
  obtain ⟨s,t,q,l,r⟩:=p
  exact ⟨t,s,q.swap,r,l⟩

theorem Lifts.plus [T1Space (Point X)](p:Lifts A h D v η)(q:Lifts A h D v' η'):Lifts A h D (v+v') (η+η'):=by
  obtain ⟨s,t,p,l,r⟩:=p
  obtain ⟨s',t',q,l',r'⟩:=q
  exact ⟨_,_,p.merge q,fun y k=>s.merge A h s' k (l _ k) (l' _ k),fun y k=>t.merge A h t' k (r _ k) (r' _ k)⟩

theorem Lifts.scale (p:Lifts A h D v η)(c:ℂ):Lifts A h D (c • v) (c • η):=by
  obtain ⟨s,t,p,l,r⟩:=p
  refine ⟨_,_,p.multiple c,?_,?_⟩
  · rw [s.scale_value];exact fun _ w=>(l _ w).smul c
  rw [t.scale_value];exact fun _ w=>(r _ w).smul c

variable (A h D)
theorem regular (a:F R)(b:F S):Lifts A h D 0 (DeRham.pull f 1 a-DeRham.pull g 1 b):=
  ⟨_,_,Agrees.regular a b,fun _ s=>PureResidueLift.regular _ (Fraction.analytic _ _ _ s
    (by change get D.l 1 _≠0;rw [view _ _ s,map_one];exact one_ne_zero)),
    fun _ s=>PureResidueLift.regular _ (Fraction.analytic _ _ _ s
    (by change get D.r 1 _≠0;rw [view _ _ s,map_one];exact one_ne_zero))⟩

variable {D} [T1Space (Point X)] {a:R}{b:S}(m:Model D a b)
include m

theorem first (w:x∈O D.l):∃η,Lifts A h D (point x) η:=by
  let c:=get D.l a x
  let q:=Model.west a c
  let q':=Model.east b c
  have l:get D.l q x=0:=by
    unfold q Model.west c
    rw [view _ _ w,map_sub,C,AlgHom.commutes,view _ _ w,Algebra.algebraMap_self_apply,sub_self]
  obtain ⟨p,l'⟩:=one_point A h D.l w q l (m.finite c)
  obtain ⟨p',u,k⟩:=m.lift c p
  let η:=u • d (f q)-(g p'*f a) • d (g b)
  let s:=Fraction.fromLog D.l p q (m.finite c)
  let t:=Fraction.fromLog D.r p' q' (m.finite_east c)
  have j:Agrees D s t η:=by
    change g q' • DeRham.pull f 1 (p • d q) -f q • DeRham.pull g 1 (p' • d q')=_
    rw [DeRham.pull_smul,DeRham.pull_smul,pull_d,pull_d,smul_smul,smul_smul,mul_comm (g q'),mul_comm (f q) (g p')]
    exact m.clearsForms c p p' u k
  have y:Supports A D.l (s.values A h) (point x):=fun z e=>(l' z e).congr
    (Filter.mem_of_superset ((opened D.l).mem_nhds e) fun _ i _=>(Fraction.logarithm A h p q _ i).symm)
  refine ⟨η,s,t,j,y,fun z e=>?_⟩
  by_cases o:z∈O D.o
  · have v:= (y z (subs D o).1).sub (PureResidueLift.regular _ (PureTangent.analytic A h D.o η o))
    rw [sub_zero] at v
    apply v.congr
    filter_upwards [j.near A h o] with r p' h'
    exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add'.mp (p' h'))
  have n:z≠x:=by intro e';apply o;rw [overlap];exact ⟨e'.symm ▸ w,e⟩
  rw [point,ite_eq_right n]
  exact PureResidueLift.regular _ (t.analytic A h e (fun d=>o (m.east_indicator c e d)))

theorem principal (x:Point X):∃η,Lifts A h D (point x) η:=by
  rcases covered D x with w|w
  · exact first A h m w
  obtain ⟨η,k⟩:=first A h m.reverse w
  exact ⟨_,k.swap⟩

end SharpPeriods.PurePrincipal
