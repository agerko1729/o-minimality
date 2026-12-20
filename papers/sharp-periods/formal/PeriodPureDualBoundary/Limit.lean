module

public import PeriodPureDualFlags

@[expose] public section

/-! # The limiting intersection satisfies all nearby equations -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualBoundary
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

variable {m:ℕ}{b:Fin m→Sect P}

open PureLinkDual (ann test)
open PureDualRows (Model)

open SaitoPolarizations (Ordinary)
open DeligneStrata (W F)
open PureLinkDual (ann_top ann_bot)
variable {B}(t:Model M N e B b)

open PureDualFlags (flat_part filtered span weight low high up down)
open PureDualRows (read value Extends line)
open HodgeWeights (Flag)
variable [Smooth X.hom][UniversallyClosed X.hom]
variable {l:ℕ}{k:0<l}(J:u.Chart k {0})

theorem closed {r:ℕ}{A:BoundarySpaces.Family r}{L:Submodule ℂ (Vec r)}
    (q:BoundarySpaces.Extends A L){f:ℂ→Vec r}(s:ContinuousAt f 0)
    (a:∀ᶠz in 𝓝[≠] 0,∀v∈A z,v ⬝ᵥ f z=0):∀v∈L,v ⬝ᵥ f 0=0:=by
  obtain ⟨_,g,h',_,rfl,m⟩:=q
  change BoundarySpaces.span (fun i=>g i 0)≤((dotProductBilin ℂ ℂ).flip (f 0)).ker
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change g i 0 ⬝ᵥ f 0=0
  have p:ContinuousAt (fun z=>g i z ⬝ᵥ f z) 0:=by
    have a':Continuous (fun z:Vec r×Vec r=>z.1 ⬝ᵥ z.2):=continuous_fst.dotProduct continuous_snd
    exact a'.continuousAt.comp ((h' i).continuousAt.prodMk s)
  refine tendsto_nhds_unique_of_eventuallyEq (l:=𝓝[≠] (0:ℂ)) (p.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_
  filter_upwards [a,m] with z y hz
  apply y
  rw [hz]
  exact Submodule.subset_span (mem_range_self i)

include t
theorem reads {z w:ℂ}(hz:z∈BoundaryDisc.puncture (c/l))(hw:0<w.im)
    (g:AlgebraicBundle.Arc.logCoord c w=l*Complex.log z)(A:Flag Q):
    u.Actual J A z=(A (u.cover.p w)).comap (u.cover.b w).toLinearMap:=by
  rw [u.reads J hz hw g,t.residue u J]
  have j:BoundaryDisc.power (0:Matrix (Fin u.C.r) (Fin u.C.r) ℂ) (-Complex.log z)=1:=by simp [BoundaryDisc.power]
  rw [j,show (1:Matrix (Fin u.C.r) (Fin u.C.r) ℂ).vecMulLinear=LinearMap.id by exact LinearMap.ext vecMul_one,
    Submodule.map_id]

theorem vanishing {A:Flag Q}(q:HodgeFlags.Step D.image A){g:Sect P}
   (v:∀x y,y∈A x →e x y (g x)=0){r:ℂ→Vec u.C.r}(s:Extends B u e g r):
   ∀w∈u.Limit J A,w ⬝ᵥ r 0=0:=by
  have j: (0:ℂ)^l=0:=zero_pow k.ne'
  have p:ContinuousAt (fun z:ℂ=>r (z^l)) 0:=s.1.continuousAt.comp_of_eq (continuousAt_id.pow l) j
  have a:=BoundaryMixed.realizes_frame D u.C u.A.toGerm J q
  have f:BoundarySpaces.Extends (u.Actual J A) (u.Limit J A):=(a.extends_iff _).mpr rfl
  rw [←congrArg r j]
  refine closed f p ?_
  obtain ⟨d',_,m⟩:=s.2
  filter_upwards [CompactRows.lift (c:=c) d' l k,BoundaryDisc.near (c:=c/l)] with z q' hz w h'
  obtain ⟨y,hy,k',l',i⟩:=q'
  rw [reads u t J hz hy l'] at h'
  rw [←i,←(m _ k').1,value,PureDualRows.read_dot]
  exact v _ _ h'

end SharpPeriods.PureDualBoundary
end

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualBoundary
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

variable {m:ℕ}{b:Fin m→Sect P}

open PureLinkDual (ann test)
open PureDualRows (Model)

open SaitoPolarizations (Ordinary)
open DeligneStrata (W F)
open PureLinkDual (ann_top ann_bot)
variable {B}(t:Model M N e B b)

open PureDualFlags (flat_part filtered span weight low high up down)
open PureDualRows (read value Extends line)
open HodgeWeights (Flag)
variable [Smooth X.hom][UniversallyClosed X.hom]
variable {l:ℕ}{k:0<l}(J:u.Chart k {0})

include t
theorem endpoints {w:Vec u.C.r}(hw:w∈u.Limit J (W N 1)) {a:Vec u.C.r}(q:a∈(line B u e).range):
    w ⬝ᵥ a=0:=by
  obtain ⟨p,rfl⟩:=q
  refine vanishing u t J (flat_part t D 1).1 (g:=B.column p) ?_ (PureDualRows.column t.pairs B u p) w hw
  intro x y k
  apply (PureDualFlags.one t x y).mp k
  rw [t.marked.bottom];exact ⟨p,rfl⟩

theorem restrict (i:Fin m):∃a:ℝ,0≤a∧∀z,High z a→
    ∀v∈u.Limit J (F N 1)⊓u.Limit J (W N 1),e (u.cover.p z) (u.cover.b z v) (b i _)=0:=by
  obtain ⟨r,h⟩:=t.continuation u i
  have k:∀v∈u.Limit J (F N 1),v ⬝ᵥ r 0=0:=by
    apply vanishing u t J ((filtered t D).step 1) _ h
    intro x y hy
    rw [PureDualKernel.first t] at hy
    exact congrFun hy i
  obtain ⟨a,g,q⟩:=h.2
  refine ⟨a,g,fun z hz v p=>?_⟩
  have l:=endpoints u t J p.2 (q z hz).2
  rwa [dotProduct_sub,k v p.1,sub_zero,value,PureDualRows.read_dot] at l

theorem holds:∀ᶠz in 𝓝[≠] (0:ℂ),u.Limit J (F N 1)⊓u.Limit J (W N 1)≤u.Actual J (F N 1) z:=by
  obtain ⟨a,_,s⟩:=CompactLimits.simultaneous (restrict u t J)
  filter_upwards [CompactRows.lift (c:=c) a l k,BoundaryDisc.near (c:=c/l)] with w q r
  obtain ⟨z,hz,hz',p,_⟩:=q
  rw [reads u t J r hz p]
  intro v hv
  change u.cover.b z v∈(F N 1) (u.cover.p z)
  rw [PureDualKernel.first t]
  exact funext fun i=>s z hz' i v hv

theorem stable_one:CompactLimits.Stable u J (F N 1) (W N 1):=by
  have f:=(filtered t D).step 1
  have g:=(flat_part t D 1).1
  have r:=BoundaryMixed.realizes_frame D u.C u.A.toGerm J f
  have s:=BoundaryMixed.realizes_frame D u.C u.A.toGerm J g
  filter_upwards [holds u t J,KashiwaraRank.bounded r s,CompactLimits.fixed u J g (weight t 1)] with z hz p v
  refine le_antisymm ?_ (Submodule.finrank_mono (le_inf hz (inf_le_right.trans v.ge)))
  exact Nat.cast_le.mp p

end SharpPeriods.PureDualBoundary
