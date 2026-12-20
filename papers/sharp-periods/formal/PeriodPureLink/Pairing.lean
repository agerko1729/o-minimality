module

public import PeriodPureLink.Product

@[expose] public section

/-! # Bilinearity and naturality of the relative cup pairing -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

theorem open_rep (v:Open D):∃g,O g v:=by
  obtain ⟨g,t⟩:=exists_rep v
  exact ⟨up g,by rw [O,raw_up];exact t⟩

def Supported (u:Rel D):=∃f,R f u∧Vanish D f

theorem supported (d:IsClosed D)(h:Supported u)(v:Open D):∃t,Joint u v t:=by
  obtain ⟨f,k,l⟩:=h
  obtain ⟨g,r⟩:=open_rep v
  obtain ⟨s,j⟩:=product d k l r
  exact ⟨s,f,g,k,l,r,j⟩

structure Pairing (D:Set X):Prop where
  closed:IsClosed D
  paths:∀x∈D,PurePotential.BasisAt x
  local_:∀u:Rel D,Supported u

namespace Pairing
variable (C:Pairing D)
def value (u:Rel D)(v:Open D):=(supported C.closed (C.local_ u) v).choose
theorem joint (u:Rel D)(v:Open D):Joint u v (C.value u v):=(supported C.closed (C.local_ u) v).choose_spec
theorem eq (h:Joint u v t):C.value u v=t:=unique C.closed C.paths (C.joint _ _) h

theorem reads (h:R f u)(k:Vanish D f)(l:O g v):Product f g (C.value u v):=by
  obtain ⟨z,p⟩:=product C.closed h k l
  rw [C.eq ⟨f,g,h,k,l,p⟩]
  exact p

def cup:Rel D→ₗ[ℂ]Open D→ₗ[ℂ]V X 2:=LinearMap.mk₂ ℂ C.value
  (by
    intro u u' v
    obtain ⟨f,p,q⟩:=C.local_ u
    obtain ⟨f',p',q'⟩:=C.local_ u'
    obtain ⟨g,k⟩:=open_rep v
    obtain ⟨r,s,w⟩:=C.reads p q k
    obtain ⟨r',s',w'⟩:=C.reads p' q' k
    refine C.eq ⟨_,_,p.add p',q.add q',k,_,s.add s',fun x=>?_⟩
    rw [map_add,LinearMap.add_apply];exact (w x).add (w' x))
  (by
    intro t u v
    obtain ⟨f,g,p,q,k,r,s,w⟩:=C.joint u v
    refine C.eq ⟨_,_,p.scale t,q.scale t,k,_,s.smul t,fun x=>?_⟩
    rw [map_smul,LinearMap.smul_apply];exact (w x).scale t)
  (by
    intro u v v'
    obtain ⟨f,p,q⟩:=C.local_ u
    obtain ⟨g,k⟩:=open_rep v
    obtain ⟨g',k'⟩:=open_rep v'
    obtain ⟨r,s,w⟩:=C.reads p q k
    obtain ⟨r',s',w'⟩:=C.reads p q k'
    refine C.eq ⟨_,g+g',p,q,k.add k',_,s.add s',fun x=>?_⟩
    rw [map_add];exact (w x).add (w' x))
  (by
    intro t u v
    obtain ⟨f,g,p,q,k,r,s,w⟩:=C.joint u v
    refine C.eq ⟨_,t • g,p,q,k.smul t,_,s.smul t,fun x=>?_⟩
    rw [map_smul];exact (w x).scale t)

theorem computes:Joint u v t ↔ C.cup u v=t:=⟨C.eq,fun e=>e ▸ C.joint _ _⟩

theorem absolute (u:Rel D)(v:V X 1):C.cup u (cut Dᶜ 1 v)=PureCup.cup X (DeligneRelativeCup.strip D 1 u) v:=by
  obtain ⟨f,h,k⟩:=C.local_ u
  obtain ⟨g,s⟩:=exists_rep v
  exact C.eq ⟨f,g,h,k,read (i _) s,_,PureCup.reads h.absolute s,fun _=>At.whole rfl⟩

end Pairing
end SharpPeriods.PureLink
end

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

variable {E:Set Y}(a':pair E⟶pair D)(p:C(Part Eᶜ,Part Dᶜ))
abbrev compactMap:=Cycles.Chains.underlying a'
abbrev Square:=(i Dᶜ).comp p=(compactMap a').comp (i Eᶜ)

theorem respects:MapsTo (compactMap a') E D:=by
  intro y e
  have q:=ConcreteCategory.congr_hom a'.hom.w (⟨y,e⟩:E)
  exact q ▸ (a'.hom.left ⟨y,e⟩).prop

theorem Joint.pull (s:Square a' p)(h:Joint u v t):
    Joint (RelativeBetti.pull 1 a' u) (map p 1 v) (map (compactMap a') 2 t):=by
  obtain ⟨f,g,k,l,m,r,w,j⟩:=h
  let a:=compactMap a'
  have e:raw Eᶜ (PureLocal.pull a g)=PureLocal.pull p (raw Dᶜ g):=by
    funext σ
    exact congrArg (fun b:C(Part Eᶜ,X)=>g (b.comp σ)) s.symm
  refine ⟨PureLocal.pull a f,PureLocal.pull a g,k.pre a',fun x i=>(l _ (respects a' i)).pull a,?_,_,read a w,fun x=>?_⟩
  · rw [O,e];exact read p m
  exact (j (a x)).pull a

theorem natural (C:Pairing D)(K:Pairing E)(s:Square a' p)(u:Rel D)(v:Open D):
    K.cup (RelativeBetti.pull 1 a' u) (map p 1 v)=map (compactMap a') 2 (C.cup u v):=
  K.eq ((C.joint _ _).pull a' p s)

end SharpPeriods.PureLink
