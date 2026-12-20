module

public import PeriodPureIsotopy.Composition

@[expose] public section

/-! # Local surface homeomorphisms and their jointly continuous inverse -/

noncomputable section
open Set Function Filter CategoryTheory Metric
open scoped Classical Topology
namespace SharpPeriods.PureIsotopy
open PureMoving (Labels uniform freeze)
open PureDisk (Atlas)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S] {p:S}

variable {ι:Type}
structure Trivial (b:Labels S X ι)(p:S) where
  U:Set S
  nhds:U∈𝓝 p
  e:U→(X≃ₜX)
  first:∀w,e ⟨p,mem_of_mem_nhds nhds⟩ w=w
  marks:∀s i,e s (b i p)=b i s.val
  forward:Continuous (fun z:U×X=>e z.1 z.2)
  backward:Continuous (fun z:U×X=>(e z.1).symm z.2)

variable [CompactSpace X][T2Space X]

theorem inverse (e:S→(X≃X))(t:Continuous (fun z:S×X=>e z.1 z.2)):
    Continuous (fun z:S×X=>(e z.1).symm z.2):=by
  apply continuous_iff_continuousAt.mpr
  intro y U u
  have k:∀ᶠz in 𝓝 y,∀w:X,e z.1 w=z.2→w∈U:=by
    apply uniform (Q:=fun z:(S×X)×X=>e z.1.1 z.2=z.1.2→z.2∈U)
    intro w
    by_cases h:e y.1 w=y.2
    · have q:U∈𝓝 w:=by
        have r:(e y.1).symm y.2=w:=(e y.1).symm_apply_eq.mpr h.symm
        rwa [←r]
      exact ((continuousAt_snd (p:=(y,w))).eventually q).mono fun _ l _=>l
    have r:Continuous (fun z:(S×X)×X=>e z.1.1 z.2):=t.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have s:Continuous (fun z:(S×X)×X=>z.1.2):=continuous_snd.comp continuous_fst
    exact ((isOpen_ne_fun r s).eventually_mem h).mono fun _ a l=>(a l).elim
  exact k.mono fun z l=>l _ ((e z.1).apply_symm_apply z.2)

theorem joint [Fintype ι](A:Atlas X)(b:Labels S X ι)(p:S)(k:Injective (fun i=>b i p)):
    Nonempty (Trivial b p):=by
  obtain ⟨f,h,r⟩:=several A k Finset.univ
  let U:={s|Good (freeze b p Finset.univ) b s f}
  let a (s:U):X≃X:=Equiv.ofBijective _ s.prop.2.1
  have q:Continuous (fun z:U×X=>a z.1 z.2):=by
    let g:U×X→S×X:=fun z=>(z.1.val,z.2)
    have l:Continuous g:=(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact continuous_iff_continuousAt.mpr fun z=>(z.1.prop.1 z.2).comp_of_eq l.continuousAt rfl
  have j:=inverse a q
  let E (s:U): X≃ₜX:=
    { toEquiv:=a s
      continuous_toFun:=q.comp ((continuous_const (y:=s)).prodMk continuous_id)
      continuous_invFun:=j.comp ((continuous_const (y:=s)).prodMk continuous_id) }
  refine ⟨⟨U,r,E,h,fun s i=>?_,q,j⟩⟩
  change f (s.val,b i p)=_
  simpa only [freeze,Finset.mem_univ,ite_true,ContinuousMap.const_apply] using s.2.2.2 i

structure Claims :Prop where
  homeomorphisms:∀{S ι:Type}[TopologicalSpace S][Fintype ι]{X:TopCat.{0}}[T2Space X][CompactSpace X]
    (_A:Atlas X)(b:Labels S X ι)(p:S),Injective (fun i=>b i p)→Nonempty (Trivial b p)

theorem verified:Claims:=⟨fun A b p k=>joint A b p k⟩
end SharpPeriods.PureIsotopy
