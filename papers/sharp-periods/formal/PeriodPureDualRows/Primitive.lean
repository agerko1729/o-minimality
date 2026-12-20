module

public import PeriodPureDualRows.Interior

@[expose] public section

/-! # Continuation of dual equations using endpoint primitives -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualRows
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings
variable {S X:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{e:Dual P Q}(h:Pairs M N e)
  {n:ℕ} (B:Motion P X n) {d:ℤ}{D:PerversePeriods.Realization Q d}
  {c:ℝ}(u:Frame D c)

abbrev value (e:Dual P Q)(v:Sect P)(z:ℂ):=read e (u.cover.b z) (v (u.cover.p z))

include h in
theorem equal {U:Set (Point S)}{a:ℝ}(g:0≤a)(k:∀z,High z a→u.cover.p z∈U)
    {v:Sect P}(s:Flat P U v){z w:ℂ}(hz:High z a)(hw:High w a):
    value u e v z=value u e v w:=by
  let Y:=BoundaryTransport.pull D u.C u.A u.Y
  have ct (r:ℂ)(hr:High r a):ContinuousAt u.cover.p r :=
    HodgeComparison.curve_continuous (Y.analytic r (lt_of_le_of_lt g hr))
  funext i
  refine CompactRows.constant (m:=fun r=>value u e v r i) (fun y hy=>?_) hz hw
  obtain ⟨b,⟨R,r,l⟩,t⟩:=D.image.identify.cover_flat Y y (lt_of_le_of_lt g hy) (Pi.single i 1)
  let E:={q:ℂ|High q a ∧u.cover.p q∈R}
  have p:E∈𝓝 y:=inter_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hy) ((ct y hy).eventually r)
  filter_upwards [RelativeBetti.joins ℂ y E p,t] with x j m
  obtain ⟨γ,q⟩:=j
  let δ:=γ.map' (f:=u.cover.p) (fun _ ⟨a,t⟩=>(ct _ (t ▸ (q a).1)).continuousWithinAt)
  change e _ (u.cover.b x (Pi.single i 1)) (v _)=e _ (u.cover.b y (Pi.single i 1)) (v _)
  have i':u.cover.b x (Pi.single i 1)=b _:=m
  have j':u.cover.b y (Pi.single i 1)=b _:=t.self_of_nhds
  rw [i',j',DeligneSystems.constant δ s (fun a=>k _ (q a).1),DeligneSystems.constant δ l (fun a=>(q a).2),h.flat]

theorem compatible {x y:Point S}(s:x=y){a:V Q x}{b:V Q y}(l:HEq a b)(v:Sect P):
    e x a (v x)=e y b (v y):=by
  subst y
  rw [eq_of_heq l]

theorem periodic (v:Sect P){z:ℂ}(hz:0<z.im):u.Y.M *ᵥ value u e v (z+1)=value u e v z:=by
  funext j
  have t:=u.cover.shift z hz (Pi.single j 1)
  rw [mulVec_single_one] at t
  change u.Y.M j ⬝ᵥ read e (u.cover.b (z+1)) (v _)=_
  rw [read_dot]
  exact compatible (u.cover.periodic z hz) t v

end SharpPeriods.PureDualRows
end

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualRows
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings
variable {S X:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{e:Dual P Q}(h:Pairs M N e)
  {n:ℕ} (B:Motion P X n) {d:ℤ}{D:PerversePeriods.Realization Q d}
  {c:ℝ}(u:Frame D c)

open CompactRows (deep mark next same)
abbrev coefficient (e:Dual P Q)(z:ℂ):=(read e (u.cover.b z)).comp (B.shift (u.cover.p z))
abbrev line (e:Dual P Q):=coefficient B u e Complex.I

include h in
theorem horizontal {z:ℂ}(hz:0<z.im):coefficient B u e z=line B u e :=
  LinearMap.ext fun p=>equal h u le_rfl (fun _ _=>mem_univ _) (B.flat p) hz Hodge.i_upper

def Extends (e:Dual P Q)(v:Sect P)(r:ℂ→Vec u.C.r):= AnalyticAt ℂ r 0 ∧
  ∃a:ℝ,0≤a ∧∀z,High z a→value u e v z=r (atDisc (c:=c) z) ∧value u e v z-r 0∈(line B u e).range

include h in
theorem column (p:Fin n→ℂ):Extends B u e (B.column p) (fun _=>line B u e p):=by
  refine ⟨analyticAt_const,0,le_rfl,fun z hz=>?_⟩
  have l:value u e (B.column p) z=line B u e p:=DFunLike.congr_fun (horizontal h B u hz) p
  exact ⟨l,by rw [l,sub_self];exact Submodule.zero_mem _⟩

include h in
theorem limit [Smooth X.hom][UniversallyClosed X.hom]{v:Sect P}(q:B.Follows v):∃r,Extends B u e v r:=by
  obtain ⟨f,l,b⟩:=q
  obtain ⟨A,t,ht,p⟩:=ProperPrimitives.boundary f B.b l u.C.U u.A.toGerm
  obtain ⟨a,g,k⟩:=deep (c:=c) p
  obtain ⟨w,hw⟩:=mark a
  let m:=value u e (B.adjust v A.p) w
  let L:=line B u e
  have r:AnalyticAt ℂ (fun y=>m+L (t y)) 0:=analyticAt_const.add ((L.toContinuousLinearMap.analyticAt _).comp ht)
  refine ⟨_,r,a,g,fun z hz=>?_⟩
  have j:=equal h u g (fun y hy=>(k y hy).1) (b A) hz hw
  have v':value u e v z=m+L (t (atDisc (c:=c) z)):=by
    change read e (u.cover.b z) (v _-B.shift _ _)=m at j
    rw [map_sub] at j
    change value u e v z-coefficient B u e z (route B.b A.p (u.cover.p z))=m at j
    rw [horizontal h B u (lt_of_le_of_lt g hz),show route B.b A.p (u.cover.p z)=_ from (k z hz).2] at j
    exact eq_add_of_sub_eq j
  refine ⟨v',t (atDisc (c:=c) z)-t 0,?_⟩
  rw [map_sub,v'];abel

theorem fixed {v:Sect P}{r:ℂ→Vec u.C.r}(q:Extends B u e v r):
    ∃a:ℝ,0≤a∧∀z,High z a→u.Y.M *ᵥ value u e v z=value u e v z:=by
  obtain ⟨_,a,g,k⟩:=q
  refine ⟨a,g,fun z w=>?_⟩
  have j:=periodic (e:=e) u v (lt_of_le_of_lt g w)
  rwa [(k _ (next w)).1,same,←(k _ w).1] at j
end SharpPeriods.PureDualRows
