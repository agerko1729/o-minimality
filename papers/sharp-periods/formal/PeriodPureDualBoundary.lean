module

public import PeriodPureDualBoundary.Limit

@[expose] public section

/-! # Both boundary tests on every disc for the dual marked model -/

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

open DeligneSystems (Identifies index Admissible Realized)
open BoundaryLattice (zero_separate)
include t

theorem stable (i p:ℤ):CompactLimits.Stable u J (F N p) (W N i):=by
  have f:=(filtered t D).step p
  have w:=(flat_part t D i).1
  have r:=weight t i
  rcases lt_trichotomy i 1 with g|rfl|g
  · exact CompactLimits.zero u J w r (low t g)
  · by_cases s:p=1
    · subst p;exact stable_one u t J
    have k:CompactLimits.Parallel (F N p):=CompactLimits.extreme (by
      rcases lt_or_gt_of_ne s with a|a
      · exact Or.inr (down t a)
      exact Or.inl (up t a))
    filter_upwards [CompactLimits.fixed u J f k,CompactLimits.fixed u J w r] with z v j
    rw [v,j]
  have x:u.Limit J (W N i)=⊤:=by
    change BoundaryMixed.limit _ _ _ _ _=_
    rw [BoundaryTransport.limit _ _ _ _ J r zero_separate w]
    change (W N i (u.cover.p Complex.I)).comap (u.cover.b Complex.I).toLinearMap=⊤
    rw [high t g,Pi.top_apply,Submodule.comap_top]
  exact CompactLimits.stable u J f w r (.of_forall fun _=>by rw [x,sup_top_eq];exact le_top)

theorem free {s a:ℕ}{T:MixedFlags.System Q s (index a)}(k:Identifies N a s T)
    (h:MixedFlags.Accepted T D):u.Free T J:=by
  apply (BoundaryMixed.rank_iff T D _ _ J h).mpr
  intro i p
  rw [k.1,k.2.1]
  exact stable u t J _ _

theorem relative {s:ℕ}{a:ℕ→ℤ}(T:MixedFlags.System Q s a)(h:MixedFlags.Accepted T D):
    ∃W,BoundaryTransport.R D u.C u.A u.Y T J W:=by
  have q:J.B.vecMulLinear=0:=by rw [t.residue u J];exact LinearMap.ext fun v=>vecMul_zero v
  exact ⟨_,AdmissibleGraded.relative (BoundaryConnection.chain T D h _ _ J) (AdmissibleGraded.simple q)⟩

theorem tests {s a:ℕ}{T:MixedFlags.System Q s (index a)}(k:Identifies N a s T)
    (h:MixedFlags.Accepted T D):BoundaryMixed.Both T D:=by
  intro r f hf
  obtain ⟨C,A,g⟩:=BoundaryMixed.chart D.image hf
  obtain ⟨c,w,⟨Y⟩⟩:=((CurveTest.small A.analytic).and (BoundaryRegular.solutions A C.t (C.matrix D.image.F))).exists
  let f':Frame D c:=⟨C,⟨A,w⟩,Y⟩
  obtain ⟨J⟩:=f'.uniform
  exact ⟨(BoundaryInvariance.local_test T h h C A f g).mpr
    ((BoundaryMixed.unipotent T D C A h J).mpr (free f' t J k h)),
    (BoundaryTransport.all D C f'.A Y T h J f g).1.mpr (relative f' t J T h)⟩

theorem admissible {s a:ℕ}(h:Realized N a s):Admissible N a s:=by
  obtain ⟨T,k,w⟩:=h
  exact ⟨T,k,fun _ D=>⟨w _ D,tests t k (w _ D)⟩⟩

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

open DeligneSystems (Identifies index Admissible Realized)
structure Result (N:Structure Q):Prop where
  comparison:Ordinary N
  deck:∀{d:ℤ}{D:PerversePeriods.Realization Q d}{c:ℝ}(u:Frame D c),u.Y.M=1
  intersections:∀{d:ℤ}{D:PerversePeriods.Realization Q d}{c:ℝ}(u:Frame D c){l:ℕ}{k:0<l}(J:u.Chart k {0}),
    J.B=0∧∀i p,CompactLimits.Stable u J (F N p) (W N i)
  discs:∀{s a:ℕ}{T:MixedFlags.System Q s (index a)},Identifies N a s T→
    ∀{d:ℤ}{D:PerversePeriods.Realization Q d},MixedFlags.Accepted T D→BoundaryMixed.Both T D
  interval:∀{a s:ℕ},Realized N a s→Admissible N a s

include t in
theorem result:Result N:=
  ⟨PureDualFlags.ordinary t,fun u=>t.deck u,fun u _ _ J=>⟨t.residue u J,stable u t J⟩,
   fun k _ _ g=>tests t k g,fun g=>admissible t g⟩

structure Claims :Prop where
  geometric:∀{S X:Space}[Smooth S.hom][Smooth X.hom][UniversallyClosed X.hom]{P Q:Pair S}
    {M:Structure P}{N:Structure Q}{e:Dual P Q}{n m:ℕ}{B:Motion P X n}{b:Fin m→Sect P},
    Model M N e B b →Result N

theorem verified:Claims:=⟨fun t=>result t⟩
end SharpPeriods.PureDualBoundary
