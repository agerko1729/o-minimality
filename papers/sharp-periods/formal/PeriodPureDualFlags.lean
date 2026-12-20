module

public import PeriodPureDualFlags.Subbundles

@[expose] public section

/-! # Transport of the dual weight grades and their polarizations -/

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

open ConstantGrades (Loops Paths)
variable {x y:Point S}
include t
theorem preserves (γ:Path x y):RationalHodge.Agrees (travel (P:=Q) γ) ((N x).W 1) ((N y).W 1):=
  RationalHodge.transport Q.space Q.degree Q.stable γ 1 γ.target (RelativeBetti.contracts_scheme S).joins
    (fun z=>(N z).W 1) (weight t 1)

theorem one (x:Point S)(v:V Q x):v∈(N x).W 1 ↔∀w∈(M x).W 0,e x v w=0:=by
  rw [t.pairs.weights,sub_self,PureLinkDual.test]

theorem bottom (x:Point S):(N x).W 0=⊥:=congrFun (low t (by decide)) x
theorem top (x:Point S):(N x).W 2=⊤:=congrFun (high t (by decide)) x

theorem loops (a:∀j:Fin 2,Loops M 0 j)(j:Fin 2):Loops N 1 j:=by
  intro x γ v k
  fin_cases j
  · change travel γ v-v∈(N x).W 0
    have g:travel γ v=v:=by
      apply (e x).injective
      ext w
      obtain ⟨r,rfl⟩:=(travel (P:=P) γ).surjective w
      rw [t.pairs.flat]
      have l:r∈(M x).W 1:=by rw [t.marked.top];trivial
      have i:travel γ r-r∈(M x).W 0:=a 1 _ γ r l
      exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans ((one t _ _).mp k _ i))).symm
    rw [g,sub_self];exact Submodule.zero_mem _
  change travel γ v-v∈(N x).W 1
  apply (one t _ _).mpr
  intro w l
  have q:travel γ w-w∈(M x).W (-1):=a 0 _ γ w l
  have g:travel γ w=w:=sub_eq_zero.mp ((t.marked.effective x).negative.le q)
  have i:=t.pairs.flat γ v w
  rw [g] at i
  rw [map_sub,LinearMap.sub_apply,i,sub_self]

theorem lower (a:Paths M 0 (1:Fin 2))(γ:Path x y)(p:ℤ)(v:V Q x)(u:v∈(N x).F p)(w:v∈(N x).W 1):
    travel γ v∈(N y).F p:=by
  rw [t.pairs.hodge,PureLinkDual.test] at u ⊢
  intro r k
  have j:r∈(M y).W 1:=by rw [t.marked.top];trivial
  obtain ⟨s,l,z,b',d⟩:=Submodule.mem_sup.mp (a _ _ γ.symm _ r k j)
  have f:travel (P:=P) γ (travel γ.symm r)=r:=by
    simpa only [Path.symm_symm] using FiniteHodge.undo P γ.symm r
  rw [←f,t.pairs.flat,←d,map_add,u s l.1,(one t _ _).mp w _ b',add_zero]

theorem paths (a:Paths M 0 (1:Fin 2))(j:Fin 2):Paths N 1 j:=by
  intro x y γ p v u k
  fin_cases j
  · exact Submodule.mem_sup_left ⟨lower t a γ p v u k,((preserves t γ) v).mpr k⟩
  change travel γ v∈(N y).F p⊓(N y).W 2⊔(N y).W 1
  rw [top t,inf_top_eq]
  rcases lt_trichotomy p 1 with l|rfl|l
  · exact Submodule.mem_sup_left ((congrFun (down t l) y).ge Submodule.mem_top)
  · rw [sup_comm]
    exact (congrFun (captures t) y).ge Submodule.mem_top
  have f:v=0:=(congrFun (up t l) x).le u
  rw [f,map_zero];exact Submodule.zero_mem _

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

open ConstantGrades (Loops Paths)
def Result (M:Structure P)(N:Structure Q):=Ordinary N ∧DeligneSystems.Span N 1 2 ∧
  ((∀j:Fin 2,Loops M 0 j)→Paths M 0 (1:Fin 2) →
  (∀x,DeligneGradedPolarization.All (N x))→DeligneSystems.Realized N 1 2)

include t in
theorem result [Smooth X.hom][UniversallyClosed X.hom]:Result M N:=
  ⟨ordinary t,span t,fun k p q=>PureConstantGrades.realize (ordinary t) (span t) q (loops t k) (paths t p)⟩

structure Claims :Prop where
  comparison:∀{S X:Space}[Smooth S.hom][Smooth X.hom][UniversallyClosed X.hom]{P Q:Pair S}
    {M:Structure P}{N:Structure Q}{e:Dual P Q}{n m:ℕ}{B:Motion P X n}{b:Fin m→Sect P},
    Model M N e B b →Result M N

theorem verified:Claims:=⟨fun t=>result t⟩
end SharpPeriods.PureDualFlags
