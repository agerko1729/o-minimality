module

public import PeriodPureDualKernel
public import PeriodPureConstantGrades

@[expose] public section

/-! # Griffiths transversality and the two ordinary mixed filtrations -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualFlags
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

include t
theorem high {p:ℤ}(g:1<p):W N p=⊤:=by
  funext x
  change (N x).W p=⊤
  rw [t.pairs.weights,show (M x).W (1-p)=⊥ from congrFun (t.marked.low (by omega)) x,ann_bot]
theorem low {p:ℤ}(g:p<1):W N p=⊥:=by
  funext x
  change (N x).W p=⊥
  rw [t.pairs.weights,show (M x).W (1-p)=⊤ from congrFun (t.marked.high (by omega)) x,ann_top]
theorem down {p:ℤ}(g:p<1):F N p=⊤:=by
  funext x
  change (N x).F p=⊤
  rw [t.pairs.hodge,show (M x).F (2-p)=⊥ from congrFun (t.marked.up (by omega)) x,ann_bot]
theorem up {p:ℤ}(g:1<p):F N p=⊥:=by
  funext x
  change (N x).F p=⊥
  rw [t.pairs.hodge,show (M x).F (2-p)=⊤ from congrFun (t.marked.down (by omega)) x,ann_top]

theorem effective (x:Point S):DeligneEffective.Effective (N x):=
  ⟨congrFun (low t (p:= -1) (by decide)) x,congrFun (down t (p:=0) (by decide)) x⟩
theorem span:DeligneSystems.Span N 1 2:=
  ⟨congrFun (low t (p:=0) (by decide)),congrFun (high t (p:=2) (by decide))⟩

theorem weight (j:ℤ):CompactLimits.Parallel (W N j):=by
  apply BettiModel.parallel Q.space Q.degree Q.stable (RelativeBetti.contracts_scheme S).joins
  intro x y γ z
  have q:RationalHodge.Agrees (travel (P:=P) γ) ((M x).W (1-j)) ((M y).W (1-j)):=
    RationalHodge.transport P.space P.degree P.stable γ 1 γ.target (RelativeBetti.contracts_scheme S).joins
      (fun z=>(M z).W (1-j)) (t.marked.weight (1-j))
  change travel (P:=Q) γ z∈(N y).W j↔z∈(N x).W j
  rw [t.pairs.weights,t.pairs.weights,PureLinkDual.test,PureLinkDual.test]
  constructor
  · exact fun p w k=>(t.pairs.flat γ z w).symm.trans (p _ ((q w).mpr k))
  intro p w k
  obtain ⟨w,rfl⟩:=(travel (P:=P) γ).surjective w
  exact (t.pairs.flat γ z w).trans (p _ ((q w).mp k))

theorem captures:W N 1⊔F N 1=⊤:=by
  funext x
  change (N x).W 1⊔(N x).F 1=⊤
  apply top_unique
  intro v _
  have g:v∈(N x).W 2:=(congrFun (high t (p:=2) (by decide)) x).ge Submodule.mem_top
  obtain ⟨w,k,a,l,rfl⟩:=Submodule.mem_sup.mp (((N x).opposed 2).spans false 1 g)
  obtain ⟨z,p,r,q,rfl⟩:=Submodule.mem_sup.mp k
  let J:=Deligne.Conjugation.lattice (N x).full
  have j:RationalHodge.conjugate (N x).full r∈(N x).F 2:=q.1
  have m:RationalHodge.conjugate (N x).full r=0:=(congrFun (up t (p:=2) (by decide)) x).le j
  have n:r=0:=J.invol.injective (m.trans (map_zero _).symm)
  rw [n,add_zero,add_comm]
  exact Submodule.add_mem_sup l p.1
end SharpPeriods.PureDualFlags
end

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualFlags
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

variable (D:PerversePeriods.Realization Q d)
include t
theorem flat_part (j:ℤ):HodgeFlags.Step D.image (W N j)∧HodgeFlags.Transverse D.image (W N j) (W N j):=by
  have q:HodgeWeights.Rational (W N j):=fun x=>(RationalHodge.rational_iff _ _).mp ((N x).rational j)
  obtain ⟨Y,l,k⟩:=(HodgeWeights.correspondence D _ q).mp (weight t j)
  exact ⟨(HodgeFlags.criterion _ _).mpr ⟨Y,l⟩,HodgeFlags.transverse _ _ _ Y Y l l le_rfl (HodgeBundles.Preserves.stable _ k)⟩

variable [Smooth X.hom][UniversallyClosed X.hom]
theorem filtered:HodgeFlags.Variation D (F N) where
  decreasing _ x:=(N x).down (by omega)
  step p:=by
    rcases lt_trichotomy p 1 with l|rfl|l
    · rw [down t l,←high t (p:=2) (by decide)];exact (flat_part t D 2).1
    · exact PureDualKernel.algebraic t D
    rw [up t l,←low t (p:=0) (by decide)];exact (flat_part t D 0).1
  transverse:=LogarithmicFlags.transverse _ _ (fun p=>by
    by_cases l:p<1
    · exact Or.inl (congrFun (down t l))
    exact Or.inr (congrFun (up t (p:=p+1) (by omega))))

theorem shared:HodgeFlags.Step D.image (W N 1⊓F N 1):=by
  have a:=(flat_part t D 1).1
  have b':=(filtered t D).step 1
  have f:HodgeFlags.Step D.image (W N 1⊔F N 1):=by
    rw [captures t,←high t (p:=2) (by decide)]
    exact (flat_part t D 2).1
  refine (MixedFlags.steps D.image _ _ a b' ?_).2
  intro x
  filter_upwards [MixedFlags.locally_constant D.image _ a x,MixedFlags.locally_constant D.image _ b' x,
    MixedFlags.locally_constant D.image _ f x] with y u v w
  have p:=MixedFlags.formula (W N 1) (F N 1) x
  have q:=MixedFlags.formula (W N 1) (F N 1) y
  omega

theorem joint (j p:ℤ):HodgeFlags.Step D.image (W N j⊓F N p) ∧
    HodgeFlags.Transverse D.image (W N j⊓F N p) (W N j⊓F N (p-1)):=by
  have f:=filtered t D
  have w:=flat_part t D j
  have g:=f.transverse (p-1)
  rw [sub_add_cancel] at g
  refine ⟨?_,CompactLimits.transverse w.2 g⟩
  rcases lt_trichotomy j 1 with k|rfl|k
  · rw [low t k,bot_inf_eq,←low t k];exact w.1
  · rcases lt_trichotomy p 1 with l|rfl|l
    · rw [down t l,inf_top_eq];exact w.1
    · exact shared t D
    rw [up t l,inf_bot_eq,←up t l];exact f.step p
  rw [high t k,top_inf_eq];exact f.step p

theorem ordinary:Ordinary N:=⟨effective t,weight t,fun _ E=>filtered t E,fun _ E i p=>(joint t E i p).1⟩
end SharpPeriods.PureDualFlags
