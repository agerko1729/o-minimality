module

public import PeriodBoundaryIndex.Theorem
public import PeriodDeligneTate
public import PeriodKashiwaraTate.Theorem

@[expose] public section

/-!
# Relative monodromy in terms of the intrinsic integer-indexed weights
-/

namespace SharpPeriods.BoundaryDiagonal

open Set Function Filter Topology AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry

set_option autoImplicit false

noncomputable section

/-!
## An intrinsic Hodge–Tate test independent of empty grades
-/

section d86shape

open scoped Schemes Classical Topology
open MixedFlags (System Accepted)
open BoundaryIndex (Wt centers)
open BoundaryMixed (weights Both)
open AdmissibleGraded (level Drops Trivial)
open AdmissibleTate (Diagonal)
open KashiwaraTate (data Vanishes)
open KashiwaraNumbers (dim jump Balanced)
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{l:ℕ}{k:ℕ→ℤ}{d:ℤ}
    (T:System P l k){D:PerversePeriods.Realization P d}(h:Accepted T D)

section
variable {V:Type}[AddCommGroup V][Module ℂ V] (W F:ℤ→Submodule ℂ V)

structure Shape:Prop where
  even:∀n,n%2≠0 → W n=W (n-1)
  tail:∀p n,n<2*p → F p ⊓ W n≤W (n-1)

variable {W F}
theorem Shape.comap {U:Type}[AddCommGroup U][Module ℂ U] (s:Shape W F)(u:U→ₗ[ℂ]V):
    Shape (fun n=>(W n).comap u) (fun n=>(F n).comap u) where
  even n t:=congrArg _ (s.even n t)
  tail p n t:=fun _ hx=>s.tail p n t hx

theorem graded {L:Set V}(M:Mixed L)(t:DeligneTate.graded M):Shape M.W M.F:=by
  refine ⟨fun n a=>?_,DeligneTate.take M t⟩
  have u:=t.1 (n/2)
  rwa [show 2*(n/2)+1=n by omega,show 2*(n/2)=n-1 by omega] at u
end

abbrev Local (s:Schemes.Point S):=Shape (fun n=>Wt T n s) (fun p=>T.G p s)
abbrev Good:=∀s,Local T s
variable (s:Schemes.Point S)(u:Local T s)(i:Fin l)
include h
theorem next:Wt T (k i.val) s=T.W i.succ s:=congrFun (BoundaryIndex.atCenter h i) s
theorem prev:Wt T (k i.val-1) s=T.W i.castSucc s:=
  BoundaryIndex.prev (BoundaryIndex.indexed h s).up (BoundaryIndex.strict T) (T.graded.first s) i

include u
theorem even (v:k i.val%2≠0):T.W i.succ s=T.W i.castSucc s:=
  (next T h s i).symm.trans ((u.even _ v).trans (prev T h s i))

theorem inf_eq (p:ℤ)(v:k i.val<2*p):T.W i.succ s⊓T.G p s=T.W i.castSucc s⊓T.G p s:=by
  refine le_antisymm (le_inf ?_ inf_le_right) (inf_le_inf_right _ (h.rising i s))
  rw [←next T h,←prev T h,inf_comm]
  exact u.tail _ _ v

theorem ordinary:Vanishes (fun p=>T.G p s) (T.W i.castSucc s) (T.W i.succ s) (k i.val):=by
  intro p v
  rw [jump,inf_comm (T.G p s) (T.W _ s),inf_comm (T.G p s) (T.W _ s),inf_eq T h s u i p v,sub_self]

end d86shape

/-!
## From the actual filtrations to diagonal Hodge types on every grade
-/

section d86diag

open scoped Schemes Classical Topology
open MixedFlags (System Accepted)
open BoundaryIndex (Wt centers)
open BoundaryMixed (weights Both)
open AdmissibleGraded (level Drops Trivial)
open AdmissibleTate (Diagonal)
open KashiwaraTate (data Vanishes)
open KashiwaraNumbers (dim jump Balanced)
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{l:ℕ}{k:ℕ→ℤ}{d:ℤ}
    (T:System P l k){D:PerversePeriods.Realization P d}(h:Accepted T D)

variable (s:Schemes.Point S)(u:Local T s)(i:Fin l)(j:Fin (T.n i+1))
private theorem vanish {a b:ℕ}(h:a=a+b):b=0:=by omega
open Hodge.Decomposition
private theorem zeroPiece {V:Type}[AddCommGroup V][Module ℂ V]{n:ℕ}(D:HodgeStructure V n)
    (i:Fin (n+1))(m:ℕ)(t:m ≤ i.val)(h:D.pure.tail m=⊥):D.H i=⊥:=by
  have a:D.pure.H i ≤ D.pure.tail m:=le_iSup₂ (f:=fun (b:Fin (n+1)) (_:m ≤ b.val)=>D.pure.H b) i t
  rw [h] at a
  exact bot_unique a

private theorem index' (n j:ℕ)(a b:ℤ)(h:b=2*a+n)(t:n<2*j):
    b<2*(a+j) ∧ MixedStrictness.level n a (a+j)≤j:=by
  unfold MixedStrictness.level
  omega

include h u
theorem low (p:ℤ)(w:k i.val<2*p):(T.graded.H s i).pure.tail (MixedStrictness.level (T.n i) (T.a i) p)=⊥:=by
  have:=MixedFlags.finite P s
  have g:=MixedFlags.growth T.graded h.rising (BoundaryMixed.decreases T h) s i p
  have a':MixedFlags.rank (T.W i.succ ⊓ T.G p) s=MixedFlags.rank (T.W i.castSucc ⊓ T.G p) s:=
    congrArg (fun L:Submodule ℂ (MixedComparison.V P s)=>Module.finrank ℂ L) (inf_eq T h s u i p w)
  exact Submodule.finrank_eq_zero.mp (vanish (a'.symm.trans g))

theorem high (a:T.n i<2*j.val):(T.graded.H s i).H j=⊥:=by
  obtain ⟨w,z⟩:=index' _ _ (T.a i) _ (T.index i).symm a
  exact zeroPiece _ j _ z (low T h s u i _ w)

theorem piece (v:j≠j.rev):(T.graded.H s i).H j=⊥:=by
  by_cases a:T.n i<2*j.val
  · exact high T h s u i j a
  have e:T.n i<2*j.rev.val:=by
    have r:j.val≠j.rev.val:=mt Fin.ext v
    have b:=j.isLt
    change _≠T.n i+1-(j.val+1) at r
    change _<2*(T.n i+1-(j.val+1))
    omega
  let H:=T.graded.H s i
  have t:H.H j.rev=⊥:=high T h s u i j.rev e
  refine bot_unique fun x hx=>?_
  have q:=H.conjugation j x hx
  rw [t] at q
  exact (H.invol x).symm.trans ((congrArg H.conjugate q).trans (map_zero _))
omit u
theorem diagonal (v:Good T):Diagonal (data T):=fun x=>piece T h x (v x)

end d86diag

/-!
## Trivial graded action drops the filtration by two across odd plateaus
-/

section d86drop

open scoped Schemes Classical Topology
open MixedFlags (System Accepted)
open BoundaryIndex (Wt centers)
open BoundaryMixed (weights Both)
open AdmissibleGraded (level Drops Trivial)
open AdmissibleTate (Diagonal)
open KashiwaraTate (data Vanishes)
open KashiwaraNumbers (dim jump Balanced)
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{l:ℕ}{k:ℕ→ℤ}{d:ℤ}
    (T:System P l k){D:PerversePeriods.Realization P d}(h:Accepted T D)

variable {K V:Type}[CommRing K][AddCommGroup V][Module K V]
    {N:Module.End K V}{W:Fin (l+1)→Submodule K V}{c:Fin l→ℤ}
    (s:AdmissibleWeights.Chain N W c)(q:Trivial N W)(t:StrictMono c)
    (u:∀i,c i%2≠0→W i.succ=W i.castSucc)
include s q t u
theorem drops:Drops N W c:=by
  have step (m:ℤ):MapsTo N (level W c m) (level W c (m-1)):=by
    change level W c m≤(level W c (m-1)).comap N
    refine iSup₂_le fun j hj v hv=>?_
    have b:=q j hv
    rw [←BoundaryIndex.prev s.weights t s.first j] at b
    exact AdmissibleGraded.rising W c (by omega) b
  have odd (m:ℤ)(hm:m%2≠0):level W c m=level W c (m-1):=by
    by_cases z:∃i,c i=m
    · obtain ⟨j,rfl⟩:=z
      rw [BoundaryIndex.next s.weights t,BoundaryIndex.prev s.weights t s.first]
      exact u j hm
    exact BoundaryIndex.unchanged m (fun i e=>z ⟨i,e⟩)
  intro j v hv
  have b:=AdmissibleGraded.inside W c j _ le_rfl hv
  by_cases a:c j%2=0
  · have p:=step _ b
    rw [odd (c j-1) (by omega),show c j-1-1=c j-2 by omega] at p
    exact p
  rw [odd _ a] at b
  simpa only [show c j-1-1=c j-2 by omega] using step _ b

end d86drop

/-!
## Relative monodromy in terms of the intrinsic integer-indexed weights
-/

section d86mono

open scoped Schemes Classical Topology
open MixedFlags (System Accepted)
open BoundaryIndex (Wt centers)
open BoundaryMixed (weights Both)
open AdmissibleGraded (level Drops Trivial)
open AdmissibleTate (Diagonal)
open KashiwaraTate (data Vanishes)
open KashiwaraNumbers (dim jump Balanced)
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{l:ℕ}{k:ℕ→ℤ}{d:ℤ}
    (T:System P l k){D:PerversePeriods.Realization P d}(h:Accepted T D)
open AdmissibleBetti (C2 MQ MC rational TQ TC e from_graded)
open RelativeBetti
variable {s:Schemes.Point S}{γ:Path s s}
local notation "W" => weights T
local notation "c" => centers T

include h in
theorem monodromy (v:Good T)(q:Monodromy.Conclusion P γ):
    C2 γ W c ∧ MQ γ W c=level (rational W s) c ∧ MC γ W c=level (W s) c:=by
  let w:RationalHodge.Weights (data T):=⟨fun x i=>h.rising i x,h.parallel⟩
  let a:=BoundaryIndex.strict T
  let y:=AdmissibleTate.typed w (diagonal T h v) γ
  let u:=from_graded w T.rational a.monotone
  let t:=AdmissibleBetti.result u q
  let k₀:=AdmissibleOperator.chain_diff (u.stalk γ) (e P s)
  let k₁:=AdmissibleOperator.chain_diff (u.complex γ) (e P s)
  have p₀ (i:Fin l)(hi:c i%2≠0):rational W s i.succ=rational W s i.castSucc:=by
    ext x
    change Monodromy.scalar P s x∈T.W i.succ s ↔ Monodromy.scalar P s x∈T.W i.castSucc s
    rw [even T h s (v s) i hi]
  have z₀:=AdmissibleGraded.relative k₀ (drops k₀ (AdmissibleTate.trivialQ w T.rational q y) a p₀)
  have z₁:=AdmissibleGraded.relative k₁ (drops k₁ (AdmissibleTate.trivial w T.rational q y) a (even T h s (v s)))
  have x:=(t.rational _).mp ((t.q.difference _).mpr z₀)
  have x':=(t.solution _).mp ((t.complex.difference _).mpr z₁)
  exact ⟨x.1,x.2.symm,x'.2.symm⟩

end d86mono

end
end SharpPeriods.BoundaryDiagonal
