module

public import PeriodDeligneLinearLog

@[expose] public section

/-! # Deck action and logarithmic correction -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLogLimits
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open CompactRows (Motion Flat value High atDisc Move line)
open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)


open DeligneLogTrace (Trace)
open DeligneLogBranch (expression)
open PureLogarithm (Log)
variable (B:Motion P X n) (v:Sect P) {f:Raw (points X) 1}

open DeligneTracedMotion (Expansion)
open BoundaryDisc (power)
open Exponential (turn)
open BoundaryLattice (Separate)
variable {r:ℂ→Vec u.C.r} {k:Vec u.C.r}
theorem fixed (p:k∈(line u B).range) : k ᵥ* u.Y.M=k := by
  obtain ⟨b,rfl⟩:=p
  have a (z:ℂ) (s:0<z.im) : value u (B.column b) z=line u B b :=
    DFunLike.congr_fun (CompactRows.horizontal u B s) b
  rw [←a Complex.I Hodge.i_upper,←CompactRows.periodic u _ Hodge.i_upper,
    a _ (CompactRows.next Hodge.i_upper),a _ Hodge.i_upper]

variable {B v}
theorem shift (p:Expansion u B v r k) : ∃a,0≤a ∧ ∀z,High z a →
    value u v z ᵥ* u.Y.M=value u v z+turn • k ∧
    value u v z=r (atDisc (c:=c) z)+logCoord c z • k ∧ value u v z-r 0∈(line u B).range := by
  obtain ⟨a,d,t⟩:=p.2.2
  refine ⟨a,d,fun z h=>⟨?_,t z h⟩⟩
  rw [←CompactRows.periodic u v (d.trans_lt h),(t _ (CompactRows.next h)).1,
    CompactRows.same,(t z h).1,show logCoord c (z+1)=logCoord c z+turn by unfold logCoord;ring,
    add_smul,add_assoc]

theorem ramified (p:Expansion u B v r k) {e:ℕ} {he:0<e} (Q:u.Chart he {0}) :
    ∃a,0≤a ∧ ∀z,High z a → ∀w:ℂ,logCoord c z=e*w →
      value u v z ᵥ* power Q.B (-w)=r (atDisc (c:=c) z) ∧ r (atDisc (c:=c) z)-r 0∈(line u B).range := by
  obtain ⟨a,b,t⟩:=shift u p
  have s:=fixed u B p.2.1
  refine ⟨a,b,fun z hz w hw=>?_⟩
  obtain ⟨q,l,j⟩:=t z hz
  have f:value u v z ᵥ* power Q.B turn=value u v z+turn • ((e:ℂ) • k):=by
    rw [Q.deck];exact DeligneLinearLog.iterate q s e
  have g:((e:ℂ) • k) ᵥ* power Q.B turn=(e:ℂ) • k:=by
    rw [smul_vecMul,(CompactRows.covered Q s).2]
  have x:=DeligneLinearLog.linear BoundaryLattice.zero_separate (mem_singleton _) Q.labels f g
  constructor
  · rw [x.2,l,hw,smul_smul,neg_mul,mul_comm w,neg_smul,add_neg_cancel_right]
  rw [l] at j
  have m:=(line u B).range.sub_mem j ((line u B).range.smul_mem (logCoord c z) p.2.1)
  convert m using 1;abel

end SharpPeriods.DeligneLogLimits


end

/-! ## Meromorphy of the algebraic rows -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLogLimits
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open CompactRows (Motion Flat value High atDisc Move line)
open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)


open DeligneLogTrace (Trace)
open DeligneLogBranch (expression)
open PureLogarithm (Log)
variable (B:Motion P X n) (v:Sect P) {f:Raw (points X) 1}

open DeligneTracedMotion (Expansion)
open BoundaryDisc (power)
open Exponential (turn)
open BoundaryLattice (Separate)
variable {r:ℂ→Vec u.C.r} {k:Vec u.C.r}
variable {B v}
open BoundaryLattice (Chart)
abbrev read (v : Sect P) (t : ℂ) := BoundaryMixed.read D.image u.C (u.A.point t) (v (u.p t))

theorem relation {I : Set ℚ} (hi : Separate I) (g : 0∈I) (Q : Chart u.Y I)
    (q : Expansion u B v r k) :
    (fun t => read u v t ᵥ* BoundaryDisc.frame u.Y Q.B t)=ᶠ[𝓝[≠] 0] r := by
  obtain ⟨a,_,h⟩ := shift u q
  filter_upwards [CompactRows.lift (c:=c) a 1 one_pos] with t ht
  obtain ⟨z,hz,hz',_,e⟩ := ht
  rw [pow_one] at e
  rw [←e,atDisc,BoundaryDisc.frame_exp _ _ Q.deck (AlgebraicBundle.Arc.left hz),
     BoundaryDisc.untwist,←vecMul_vecMul]
  have w : value u v z=read u v (Complex.exp (logCoord c z)) ᵥ* u.Y.Y (logCoord c z) :=
    BoundaryTransport.coordinate D.image u.C u.A u.Y hz _
  rw [←w]
  obtain ⟨p,l,_⟩:=h z hz'
  have j:value u v z ᵥ* power Q.B turn=value u v z+turn • k:=by rw [Q.deck,p]
  have s:k ᵥ* power Q.B turn=k:=by rw [Q.deck,fixed u B q.2.1]
  rw [(DeligneLinearLog.linear hi g Q.labels j s).2,l,neg_smul,add_neg_cancel_right]

theorem meromorphic (q : Expansion u B v r k) (i : Fin u.C.r) :
    MeromorphicAt (row D.image u.C v i ∘ u.A.point) 0 := by
  obtain ⟨Q⟩ := BoundaryRegular.unramified u.A.toGerm (BoundaryMixed.rational D u.C) u.Y
    (BoundaryLattice.represents_left 0)
  let L := BoundaryDisc.frame u.Y Q.B
  have k := relation u (BoundaryLattice.left_closed 0) (by simp) Q q
  have a : MeromorphicAt (fun t => (r t ᵥ* (L t)⁻¹) i) 0 :=
    MeromorphicAt.fun_sum (s:=Finset.univ) fun j _ => (analyticAt_pi_iff.mp q.1 j).meromorphicAt.mul ((Q.rep.inv Q.unit) j i).meromorphic
  apply a.congr
  filter_upwards [k,BoundaryDisc.near (c:=c)] with t h t'
  have p := (isUnit_iff_isUnit_det _).mp (BoundaryDisc.invertible u.Y Q.B t')
  change read u v t ᵥ* L t=r t at h
  rw [←h,vecMul_vecMul,mul_nonsing_inv (L t) p,vecMul_one]
  rfl


end SharpPeriods.DeligneLogLimits


end

/-! ## The untwisted period and the limiting Hodge flags -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLogLimits
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open CompactRows (Motion Flat value High atDisc Move line)
open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)


open DeligneLogTrace (Trace)
open DeligneLogBranch (expression)
open PureLogarithm (Log)
variable (B:Motion P X n) (v:Sect P) {f:Raw (points X) 1}

open DeligneTracedMotion (Expansion)
open BoundaryDisc (power)
open Exponential (turn)
open BoundaryLattice (Separate)
variable {r:ℂ→Vec u.C.r} {k:Vec u.C.r}
variable {B v} (p:Expansion u B v r k) {e:ℕ} {he:0<e} (Q:u.Chart he {0})
    {F:HodgeWeights.Flag P} (s:HodgeFlags.Step D.image F) (m:∀x,v x∈F x)
include p s m in
theorem belongs : r 0∈u.Limit Q F := by
  let a:=fun w:ℂ=>w^e
  have j:a 0=0:=zero_pow he.ne'
  have f:AnalyticAt ℂ (r∘a) 0 := (j.symm ▸ p.1).comp (analyticAt_id.pow e)
  rw [←j]
  apply (BoundaryMixed.realizes_frame D u.C u.A.toGerm Q s).value f
  obtain ⟨b,_,t⟩:=ramified u p Q
  filter_upwards [CompactRows.lift (c:=c) b e he,BoundaryDisc.near (c:=c/e)] with w hw h
  obtain ⟨z,hz,l,i,y⟩:=hw
  change r (w^e)∈u.Actual Q F w
  rw [u.reads Q h hz i,←y]
  refine ⟨value u v z,?_,(t z l _ i).1⟩
  change (u.cover.b z) (value u v z)∈F (u.cover.p z)
  rw [value,LinearEquiv.apply_symm_apply];exact m _

variable (B) {ι:Type} [Fintype ι] (b:ι→Sect P) {W:HodgeWeights.Flag P}
    (t:∀i,∃r k,Expansion u B (b i) r k)
    (g:F=span b) (w:HodgeFlags.Step D.image W) (j:∀x,(B.shift x).range≤W x)
include s t g w j in
theorem images : ∀ᶠ y:ℂ in 𝓝[≠] 0,u.Actual Q F y≤u.Limit Q F⊔u.Limit Q W := by
  have a (i:ι):∃a,0≤a ∧ ∀z,High z a → ∀y:ℂ,logCoord c z=e*y →
      value u (b i) z ᵥ* power Q.B (-y)∈u.Limit Q F⊔u.Limit Q W := by
    obtain ⟨r,k,h⟩:=t i
    obtain ⟨v,hv,p⟩:=ramified u h Q
    have m' x : b i x∈F x:=g.symm ▸ Submodule.subset_span (mem_range_self i)
    have f:=belongs u h Q s m'
    refine ⟨v,hv,fun z hz y hy => ?_⟩
    obtain ⟨l,n⟩:=p z hz y hy
    rw [l]
    exact Submodule.mem_sup.mpr ⟨_,f,_,CompactLimits.contain u B Q w j n,by abel⟩
  obtain ⟨v,_,p⟩:=CompactLimits.simultaneous a
  filter_upwards [CompactRows.lift (c:=c) v e he,BoundaryDisc.near (c:=c/e)] with y a' h
  obtain ⟨z,hz,hz',r',_⟩:=a'
  rw [u.reads Q h hz r',Submodule.comap_equiv_eq_map_symm,Submodule.map_le_iff_le_comap,
    Submodule.map_le_iff_le_comap,show F (u.cover.p z)=_ from congrFun g _,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact p z hz' i _ r'

def Claims:=∀{S X:Space} [Smooth S.hom] {P:Pair S} {n:ℕ} {d:ℤ} {D:PerversePeriods.Realization P d}
    {c:ℝ} (u:Frame D c) (B:Motion P X n) (v:Sect P) {r:ℂ→Vec u.C.r} {k:Vec u.C.r},
    Expansion u B v r k → (∀i,MeromorphicAt (row D.image u.C v i ∘ u.A.point) 0) ∧
    ∀ {e:ℕ} {he:0<e} (Q:u.Chart he {0}) (F:HodgeWeights.Flag P),
      HodgeFlags.Step D.image F → (∀x,v x∈F x) → r 0∈u.Limit Q F
theorem verified : Claims:=fun u _ _ _ _ p => ⟨meromorphic u p,fun Q _ => belongs u p Q⟩

end SharpPeriods.DeligneLogLimits
