module

public import PeriodPureMoving.Disk

@[expose] public section

/-! # Freezing finitely many moving points simultaneously -/

noncomputable section
open Set Function Filter CategoryTheory
open scoped Classical Topology
namespace SharpPeriods.PureMoving
open PureMarks PureDisk PureIndex PureMeridian
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {A:Atlas X}
variable {S:Type} [TopologicalSpace S] {p:S}

variable {ι:Type}[Fintype ι]
abbrev Labels (S:Type)[TopologicalSpace S](X:TopCat.{0})(ι:Type):=ι→C(S,X)
variable {a b c:Labels S X ι}

def At (c d:Labels S X ι)(s:S)(g:S×X→X):=∀w:X,
    ContinuousAt g (s,w) ∧ ∀j,g (s,w)=d j s ↔ w=c j s

def Changes (c d:Labels S X ι)(s:S):= ∃g:S×X→X,(∀w,g (s,w)=w) ∧ ∀ᶠt in 𝓝 s,At c d t g

omit [Fintype ι] in
theorem Changes.refl (c:Labels S X ι)(p:S):Changes c c p :=
  ⟨Prod.snd,fun _=>rfl,Filter.Eventually.of_forall (fun _ _=>⟨continuousAt_snd,fun _=>Iff.rfl⟩)⟩

omit [Fintype ι] in
theorem Changes.trans (h:Changes a b p)(k:Changes b c p):Changes a c p:=by
  obtain ⟨g,m,i⟩:=h
  obtain ⟨f,n,j⟩:=k
  refine ⟨fun z=>f (z.1,g z),fun w=>(n _).trans (m w),?_⟩
  filter_upwards [i,j] with t r s w
  have e:ContinuousAt (fun z:S×X=>(z.1,g z)) (t,w):=continuousAt_fst.prodMk (r w).1
  exact ⟨(s _).1.comp_of_eq e rfl,fun l=>((s _).2 l).trans ((r w).2 l)⟩

variable [T2Space X][CompactSpace X]
def freeze (c:Labels S X ι)(p:S)(J:Finset ι):Labels S X ι:=
  fun j=>if j∈J then ContinuousMap.const _ (c j p) else c j

omit [T2Space X][CompactSpace X][Fintype ι] in
theorem here (c:Labels S X ι)(p:S)(J:Finset ι)(j:ι): freeze c p J j p=c j p:=by
  unfold freeze
  split_ifs <;>rfl

theorem one (A:Atlas X)(k:Injective (fun j=>c j p))(i:ι):Changes c (freeze c p {i}) p:=by
  let U:= {x:X|∀j,j≠i→c j p≠x}
  have u:U∈𝓝 (c i p):=by
    change ∀ᶠx in 𝓝 (c i p),∀j,j≠i→c j p≠x
    apply eventually_all.mpr
    intro j
    by_cases m:j=i
    · exact .of_forall fun _ l=>(l m).elim
    exact (eventually_ne_nhds (k.ne (Ne.symm m))).mono fun _ l _=>l.symm
  obtain ⟨d⟩:=shift A u
  refine ⟨d.move (c i),d.fixed (c i),?_⟩
  apply uniform (Q:=fun z=>ContinuousAt (d.move (c i)) z ∧
    ∀j,d.move (c i) z=freeze c p {i} j z.1 ↔z.2=c j z.1)
  intro w
  refine (d.near (c i) w).and (eventually_all.mpr fun j=>?_ )
  by_cases m:j=i
  · subst j
    rw [freeze,ite_eq_left (Finset.mem_singleton_self i)]
    exact d.at_mark (c i) w
  rw [freeze,ite_eq_right (mt Finset.mem_singleton.mp m)]
  exact d.away (c i) (c j) (fun e=>e j m rfl) w

theorem several (A:Atlas X)(k:Injective (fun j=>c j p))(J:Finset ι):Changes c (freeze c p J) p:=by
  induction J using Finset.induction_on with
  | empty =>
    rw [show freeze c p ∅=c by funext j;simp [freeze]]
    exact .refl c p
  | @insert i J _ h =>
    have y:Injective (fun j=>freeze c p J j p):= by simpa only [here] using k
    have z:freeze (freeze c p J) p {i}=freeze c p (insert i J):=by
      funext j
      rw [freeze,here]
      by_cases v:j=i <;> simp [freeze,v]
    rw [←z]
    exact h.trans (one A y i)

theorem move (A:Atlas X)(k:Injective (fun j=>c j p)):
    ∃g:S×X→X,(∀w,g (p,w)=w) ∧∀ᶠs in 𝓝 p,∀w,ContinuousAt g (s,w) ∧∀j,g (s,w)=c j p ↔ w=c j s:=by
  simpa only [Changes,At,freeze,Finset.mem_univ,ite_true,ContinuousMap.const_apply] using several A k Finset.univ

end SharpPeriods.PureMoving
