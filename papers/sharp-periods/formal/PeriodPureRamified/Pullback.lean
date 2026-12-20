module

public import PeriodPureRamified.Order

@[expose] public section

/-! # Pullback of logarithmic differentials and meridian periods -/

noncomputable section
open Set CategoryTheory Function Filter
open scoped Classical Topology
namespace SharpPeriods.PureRamified
open PureMeridian PureLogarithm PureCup PureDisk PureGerms PureMarks PurePole
variable {X Y:TopCat.{0}}(A:Atlas X)(B:Atlas Y)(p:C(X,Y))(x:X)

variable {A B p x} (h:Holomorphic A B p){M:Finset X}{N:Finset Y}(m:MapsTo p (W M) (W N))

variable {f:Raw Y 1}
include h m in
theorem pull_zero (j:Local B N f (p x) 0):Local A M (PureLocal.pull p f) x 0:=by
  obtain ⟨a,r,t⟩:=j
  simp only [zero_smul,add_zero] at t
  refine ⟨a∘p,regular h r,?_⟩
  filter_upwards [p.continuous.continuousAt.eventually t] with y k b
  rw [zero_smul,add_zero];exact (k (m b)).map p

include h m in
theorem pull_residue {n:ℕ}(l:Order (coordinate A B p x) (center A x) n)(u:p x∈N)
    {v:ℂ}(j:Local B N f (p x) v):Local A M (PureLocal.pull p f) x (v*n):=by
  obtain ⟨a,r,t⟩:=j
  obtain ⟨b,s,d⟩:=adjust h l
  refine ⟨a∘p+v • b,(regular h r).add (analyticAt_const.mul s),?_⟩
  filter_upwards [p.continuous.continuousAt.eventually t,d] with y q w k
  have e:p y≠p x:=fun f'=>(m k) (f'.symm ▸ u)
  refine ((q (m k)).map p).change ?_
  filter_upwards [w e] with z c
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,comp_apply] at c ⊢
  linear_combination v*c

include h m in
theorem pull [T1Space X](j:Log B N f):Log A M (PureLocal.pull p f):=by
  intro x
  obtain ⟨v,s,t⟩:=j (p x)
  by_cases a:p x∈N
  · obtain ⟨n,_,l⟩:=exists_order h m a
    exact ⟨_,fun b=>((m b) a).elim,pull_residue h m l a t⟩
  rw [s a] at t
  exact ⟨_,fun _=>rfl,pull_zero h m t⟩

end SharpPeriods.PureRamified
end

noncomputable section
open Set CategoryTheory Function Filter
open scoped Classical Topology
namespace SharpPeriods.PureRamified
open PureMeridian PureLogarithm PureCup PureDisk PureGerms PureMarks PurePole
variable {X Y:TopCat.{0}}(A:Atlas X)(B:Atlas Y)(p:C(X,Y))(x:X)

variable {A B p x} (h:Holomorphic A B p){M:Finset X}{N:Finset Y}(m:MapsTo p (W M) (W N))

def between:C(Space M,Space N):=⟨fun y=>⟨p y,m y.prop⟩,(p.continuous.comp continuous_subtype_val).subtype_mk _⟩
abbrev map:H N→ₗ[ℂ]H M:=PureGerms.map (between m) 1

theorem read {u:H N}{f:Raw Y 1}(k:ReadsIn N f u):ReadsIn M (PureLocal.pull p f) (map m u):=
  PureGerms.read (X:=Space N) (Y:=Space M) (between m) (f:=raw (W N) f) (u:=u) k

theorem res_eq (u:V Y 1):map m (res N u)=res M (PureGerms.map p 1 u):=by
  obtain ⟨f,k⟩:=exists_rep u
  exact PureCup.unique (read m (PureGerms.read (i _) k)) (PureGerms.read (i _) (PureGerms.read p k))

include h in
theorem flag [T1Space X]:(PureLogarithm.flag B N).map (map m) ≤ PureLogarithm.flag A M:=by
  rintro _ ⟨u,⟨f,k,t⟩,rfl⟩
  exact ⟨_,read m k,pull h m t⟩

variable (S:System A M)(T:System B N)(u:H N)

def Law :=∀x:M,
  (p x∉N→S.periods (map m u) x=0) ∧
  ∀e:p x∈N,∀n,Order (coordinate A B p x) (center A x) n →
    S.periods (map m u) x=T.periods u ⟨p x,e⟩ * n

include h in
theorem forms (k:u∈PureLogarithm.flag B N):Law m S T u:=by
  obtain ⟨f,l,t⟩:=k
  intro x
  obtain ⟨v,j,b⟩:=t (p x)
  refine ⟨fun c=>?_,fun e n a=>?_⟩
  · rw [j c] at b
    exact (detect S (read m l) x (pull_zero h m b)).trans (zero_mul _)
  rw [detect S (read m l) x (pull_residue h m a e b),detect T l ⟨_,e⟩ b,mul_right_comm]

include h in
theorem law [CompactSpace Y][T2Space Y](c:PureOpen.Complete T):Law m S T u:=by
  obtain ⟨v,v',r⟩:=c (PureOpen.period T u)
  have e:T.periods v=T.periods u:=congrArg Subtype.val r
  have t:u-v∈T.periods.ker:=by change T.periods (u-v)=0;rw [map_sub,e,sub_self]
  rw [T.kernel] at t
  obtain ⟨w,w'⟩:=t
  have q:S.periods (map m u)=S.periods (map m v):=by
    rw [←sub_eq_zero,←map_sub,←map_sub,←w',res_eq]
    exact S.vanishing _
  unfold Law
  rw [q,←e]
  exact forms h m S T v v'

end SharpPeriods.PureRamified
