module

public import PeriodPureIsotopy.Surface

@[expose] public section

/-! # Joint motion of finitely many distinct labels -/

noncomputable section
open Set Function Filter CategoryTheory Metric
open scoped Classical Topology
namespace SharpPeriods.PureIsotopy
open PureMoving (Labels uniform freeze)
open PureDisk (Atlas)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S] {p:S}

variable {ι:Type}{a b c:Labels S X ι}

def Good (a b:Labels S X ι)(s:S)(g:S×X→X):=
  (∀w,ContinuousAt g (s,w)) ∧ Bijective (fun w=>g (s,w)) ∧∀i,g (s,a i s)=b i s
def Slides (a b:Labels S X ι)(p:S):=∃g:S×X→X,(∀w,g (p,w)=w)∧∀ᶠs in 𝓝 p,Good a b s g

theorem Slides.refl (c:Labels S X ι)(p:S):Slides c c p :=
  ⟨Prod.snd,fun _=>rfl,.of_forall (fun _=>⟨fun _=>continuousAt_snd,bijective_id,fun _=>rfl⟩)⟩

theorem Slides.trans (h:Slides a b p)(k:Slides b c p):Slides a c p:=by
  obtain ⟨g,m,i⟩:=h
  obtain ⟨f,n,j⟩:=k
  refine ⟨fun z=>f (z.1,g z),fun w=>(n _).trans (m w),?_⟩
  filter_upwards [i,j] with t r s
  refine ⟨fun w=>?_,s.2.1.comp r.2.1,fun l=>?_⟩
  · have e:ContinuousAt (fun z:S×X=>(z.1,g z)) (t,w):=continuousAt_fst.prodMk (r.1 w)
    exact (s.1 _).comp_of_eq e rfl
  change f (t,g (t,a l t))=_
  rw [r.2.2,s.2.2]

variable [Fintype ι][T2Space X]

theorem one (A:Atlas X)(k:Injective (fun j=>c j p))(i:ι):Slides (freeze c p {i}) c p:=by
  let U:={x:X|∀j,j≠i →c j p≠x}
  have u:U∈𝓝 (c i p):=by
    change ∀ᶠx in 𝓝 (c i p),∀j,j≠i→c j p≠x
    apply eventually_all.mpr
    intro j
    by_cases n:j=i
    · exact .of_forall fun _ t=>(t n).elim
    exact (eventually_ne_nhds (k.ne (Ne.symm n))).mono fun _ l _=>l.symm
  obtain ⟨d⟩:=disk A u
  obtain ⟨g,f,t⟩:=d.moves (c i) rfl
  have e:∀ᶠs in 𝓝 p,∀j,j≠i→c j s∉d.support:=by
    apply eventually_all.mpr
    intro j
    by_cases n:j=i
    · exact .of_forall fun _ l=>(l n).elim
    have y:c j p∉d.support:=fun l=>d.subset l j n rfl
    exact ((c j).continuous.continuousAt.eventually (d.closed.isOpen_compl.mem_nhds y)).mono fun _ l _=>l
  refine ⟨g,f,?_⟩
  filter_upwards [t,e] with s q r
  refine ⟨q.1,q.2.1,fun j=>?_⟩
  by_cases l:j=i
  · subst j
    simpa only [freeze,Finset.mem_singleton_self,ite_true,ContinuousMap.const_apply] using q.2.2.1
  rw [freeze,ite_eq_right (mt Finset.mem_singleton.mp l)]
  exact q.2.2.2 _ (r j l)

theorem several (A:Atlas X)(k:Injective (fun j=>c j p))(J:Finset ι):Slides (freeze c p J) c p:=by
  induction J using Finset.induction_on with
  | empty =>
    rw [show freeze c p ∅=c by funext j;simp [freeze]]
    exact .refl c p
  | @insert i J _ h =>
    have y:Injective (fun j=>freeze c p J j p):= by simpa only [PureMoving.here] using k
    have z:freeze (freeze c p J) p {i}=freeze c p (insert i J):=by
      funext j
      rw [freeze,PureMoving.here]
      by_cases v:j=i <;>simp [freeze,v]
    rw [←z]
    exact (one A y i).trans h

end SharpPeriods.PureIsotopy
