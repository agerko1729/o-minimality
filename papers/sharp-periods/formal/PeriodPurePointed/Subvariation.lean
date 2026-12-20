module

public import PeriodPureUnorderedStrata

@[expose] public section

/-! # Admissibility of a mixed subvariation without an upper bound on weight -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PurePointed
open Schemes (Space Point along pull pr₁ pr₂ pullMap)
open GeometricPeriods (Pair)
open DeligneStrata (Structure F W)
open DeligneSubflags (Sub)
open DeligneDescentFlags (joint)
open DeligneSystems (Span Admissible Realized index)
open SaitoPolarizations (Ordinary All project)
open scoped Schemes
variable {S:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{f:BoundaryProjection.Map P Q}
  (q:Sub f M N)(h:Ordinary N){d l:ℕ}(s:Span N d l)

include q h s in
theorem ordinary:Ordinary M:=by
  let E:=PerversePeriods.canonical Q 0
  have v (x):DeligneEffective.Effective (M x):=DeligneExceptional.automatic (q.maps x) (q.into x) (h.effective x)
  have w (j:ℤ):DeligneMorphism.Parallel (W M j):=by
    rw [←q.weights]
    exact DeligneInjection.parallel f _ (h.parallel j)
  let n:=index d l-1
  have e:W M n=⊤:=funext (q.top _ s.2)
  have a {i:ℤ}(D:PerversePeriods.Realization P i): HodgeFlags.Step D.image ⊤:=by
    obtain ⟨Y,r,_⟩:=(HodgeWeights.correspondence D (W M n) (fun x=>
      (RationalHodge.rational_iff _ _).mp ((M x).rational _))).mp (w n)
    rw [e] at r
    exact (HodgeFlags.criterion _ _).mpr ⟨Y,r⟩
  have k {i:ℤ}(D:PerversePeriods.Realization P i)(j p:ℤ):HodgeFlags.Step D.image (joint M j p):=by
    rw [←q.both]
    apply DeligneInjection.step f D E q.into (a D) _ (h.joint 0 E j p)
    rw [q.both]
    apply DeligneSubflags.constant D w (fun x=>(v x).negative)
    intro l b x
    rw [←q.both]
    exact DeligneInjection.upper f D E q.into (a D) _ (h.joint 0 E l b) x
  refine ⟨v,w,fun i D=>?_,fun _ D=>k D⟩
  have z (p:ℤ):HodgeFlags.Step D.image (F M p):=by
    have t:=k D n p
    rwa [joint,e,top_inf_eq] at t
  refine ⟨fun p x=>(M x).down (by omega),z,fun p=>?_⟩
  have t:=h.hodge 0 E
  rw [←q.hodge,←q.hodge]
  exact DeligneInjection.transverse f D E _ _ (t.step _) (t.step _) (t.decreasing p) (t.transverse p)
    (by rw [q.hodge];exact z _) (by rw [q.hodge];exact z _)

end SharpPeriods.PurePointed
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PurePointed
open Schemes (Space Point along pull pr₁ pr₂ pullMap)
open GeometricPeriods (Pair)
open DeligneStrata (Structure F W)
open DeligneSubflags (Sub)
open DeligneDescentFlags (joint)
open DeligneSystems (Span Admissible Realized index)
open SaitoPolarizations (Ordinary All project)
open scoped Schemes
variable {S:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{f:BoundaryProjection.Map P Q}
  (q:Sub f M N)(h:Ordinary N){d l:ℕ}(s:Span N d l)

include q h in
theorem grades (g:Ordinary M)(t:All h):All g:=by
  intro n
  obtain ⟨D,e⟩:=t n
  let u:=project f q.maps (↑n-1) n
  let A:SaitoPolarizations.Forms M (↑n-1) n:=fun x=>(D x).H.B.compl₁₂ (u x) (u x)
  refine SaitoPolarizations.scaled g A ?_ ?_
  · intro x y γ a b
    change (D y).H.B (u y _) (u y _)=(D x).H.B (u x a) (u x b)
    have z (k):u y (SaitoPolarizations.act g γ _ _ k)=SaitoPolarizations.act h γ _ _ (u x k):=
      SaitoPolarizations.commute g h f q.maps γ k
    rw [z,z]
    exact e x y γ _ _
  intro x
  let r:=q.maps x
  have k:DelignePolarizedSub.Embeds (D x).polarization (u x) ((M x).gr_full n) ((M x).grF n):=
    ⟨((M x).pure n).opposed false, DeligneGradedMap.into r _ _ (q.into x),
      DeligneGradedMap.rational r _ _,DeligneGradedMap.hodge r _ _⟩
  obtain ⟨B,m,hm,_,_,w⟩:=k.polarized
  refine ⟨DeligneLayers.layer B (DeligneLayers.vanishes (M x) (g.effective x) n),m,Nat.cast_pos.mpr hm,?_⟩
  apply LinearMap.ext;intro a
  apply LinearMap.ext;intro b
  change B.H.B a b=_
  erw [w,nsmul_eq_mul,Complex.ofReal_natCast]
  rfl

include q in
theorem admissible (v:Admissible N d l):Admissible M d l:=by
  obtain ⟨a,h,b⟩:=SaitoPolarizations.criterion.mp (DeligneSubquotient.realizes v)
  have g:=ordinary q h a
  have r:Realized M d l:=SaitoPolarizations.criterion.mpr ⟨⟨q.bot _ a.1,q.top _ a.2⟩,g,grades q h g b⟩
  exact DeligneSubquotient.pulls f q.maps q.into r v

end SharpPeriods.PurePointed
