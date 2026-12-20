module

public import PeriodPureGerms.Maps

@[expose] public section

/-! # Germs of primitive functions on arbitrary open subsets -/

noncomputable section
open Set CategoryTheory Filter
open scoped Classical Topology
namespace SharpPeriods.PureGerms
open Cycles.Chains Cycles.Transport PureCup PureDisk PureLocal
variable {X Y:TopCat.{0}} {I:Type} {U:Set X} {f g:Raw X 1} {a b:X→ℂ}

theorem Near.add {x:X}(h:Near f x a)(k:Near g x b):Near (f+g) x (a+b):=by
  obtain ⟨U,u,p⟩:=h
  obtain ⟨W,w,q⟩:=k
  refine ⟨_,inter_mem u w,fun σ s=>?_⟩
  rw [Pi.add_apply,p σ (fun j=>(s j).1),q σ (fun j=>(s j).2)]
  exact (add_sub_add_comm ..).symm

theorem Near.smul {x:X}(h:Near f x a)(v:ℂ):Near (v • f) x (v • a):=by
  obtain ⟨U,u,p⟩:=h
  refine ⟨_,u,fun σ s=>?_⟩
  rw [Pi.smul_apply,p σ s]
  exact smul_sub ..

theorem Near.sub {x:X}(h:Near f x a)(k:Near g x b):Near (f-g) x (a-b):=by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

theorem Near.global (a:X→ℂ)(x:X):Near (delta a) x a:=⟨univ,univ_mem,fun _ _=>rfl⟩

theorem Near.vary {x:X}(h:Near f x a)(k:a=ᶠ[𝓝 x]b):Near f x b:=
  h.change (k.mono fun _ e=>by rw [e,k.eq_of_nhds,sub_self,sub_self])

theorem Near.of_equal {x:X}(h:Near f x a)(k:Equal g f x):Near g x a:=by
  obtain ⟨U,u,p⟩:=h
  obtain ⟨W,w,q⟩:=k
  exact ⟨_,inter_mem u w,fun σ s=>(q σ fun j=>(s j).2).trans (p σ fun j=>(s j).1)⟩

theorem ClosedIn.mono (h:ClosedIn U f){U':Set X}(t:U'⊆U):ClosedIn U' f:=fun σ k=>h σ fun j=>t (k j)

theorem ClosedIn.global (h:diff f=0)(U:Set X):ClosedIn U f:=fun σ _=>congrFun h σ

theorem outside (h:IsOpen U) {y:Part U}(k:Near (raw U f) y (a ∘ i U)):Near f y a:=by
  obtain ⟨W,w,q⟩:=k
  have t:((i U) '' W)∈𝓝 (y:X):=h.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds w
  refine ⟨_,t,fun σ s=>?_⟩
  have d:σ∈within U 1:=by
    intro j;obtain ⟨x,_,r⟩:=s j;rw [←r];exact x.prop
  apply q (lift σ d)
  intro j
  obtain ⟨x,hx,r⟩:=s j
  exact (show x=lift σ d j from Subtype.ext r) ▸ hx

theorem glueIn (h:IsOpen U) (a:X→X→ℂ)(k:∀x∈U,∀ᶠy in 𝓝 x,Same y (a x) (a y)):
    ∃f:Raw X 1,ClosedIn U f ∧ ∀x∈U,Near f x (a x):=by
  let b:Part U→Part U→ℂ:=fun x=>a x ∘ i U
  have p:Coherent b:=fun x=>
    (((i U).continuous.continuousAt.eventually (k x x.prop)).mono fun _ r=>(i U).continuous.continuousAt.eventually r)
  obtain ⟨f,⟨v,t⟩,_⟩:=glue p
  refine ⟨up f,closed_iff.mpr (by rw [raw_up];exact v),fun x hx=>outside h (y:=⟨x,hx⟩) ?_⟩
  rw [raw_up];exact t ⟨x,hx⟩

end SharpPeriods.PureGerms
