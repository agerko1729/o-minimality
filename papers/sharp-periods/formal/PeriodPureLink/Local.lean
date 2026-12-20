module

public import PeriodPureHigher
public import PeriodPurePairLattice

@[expose] public section

/-! # Relative coboundaries and local singular cochains -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

abbrev Rel (D:Set X):=DeligneRelativeCup.V D 1
abbrev Open (D:Set X):=V (Part Dᶜ) 1
abbrev R (f:Raw X 1)(u:Rel D):=DeligneRelativeCup.Reads f u
abbrev O (g:Raw X 1)(v:Open D):=Reads (raw Dᶜ g) v
variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

theorem R.add (h:R f u)(j:R g u'):R (f+g) (u+u'):=by
  have l:extend (f+g)=extend f+extend g:=ext_atoms fun σ=>by simp
  intro c z a;rw [l,LinearMap.add_apply,h c z a,j c z a];rfl

theorem R.scale (h:R f u)(t:ℂ):R (t • f) (t • u):=by
  have l:extend (t • f)=t • extend f:=ext_atoms fun σ=>by simp
  intro c z a;rw [l,LinearMap.smul_apply,h c z a];rfl

theorem R.sub (h:R f u)(j:R g u'):R (f-g) (u-u'):=by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (j.scale (-1))

theorem exact_rel:R (D:=D) f 0 ↔ ∃a:X→ℂ,(∀x∈D,a x=0)∧f=delta a:=by
  constructor
  · intro h
    let q:=(supports (within D 0)).mkQ
    have k:(q.comp (Cycles.Chains.boundary X 0)).ker≤(extend f).ker:=by
      intro c hc
      have t:IsCycle D 1 c:=by
        change Cycles.Chains.boundary X 0 c∈supports (within D 0)
        rw [←Submodule.ker_mkQ (supports (within D 0))];exact hc
      obtain ⟨z,hz⟩:=t.represents
      exact h c z hz
    obtain ⟨p,e⟩:=Cochains.factor _ _ k
    let a:=fun x:X=>p (q (atom (ContinuousMap.const (Delta 0) x)))
    refine ⟨a,fun x hx=>?_,?_⟩
    · have r:atom (ContinuousMap.const (Delta 0) x)∈q.ker:=by
        rw [Submodule.ker_mkQ];exact supported_atom (fun _=>hx)
      exact (congrArg p r).trans (map_zero _)
    rw [change_diff]
    have r:extend (fun σ:Simp X 0=>a (atV σ 0))=p.comp q:=by
      apply ext_atoms
      intro σ
      rw [extend_atom]
      have j:ContinuousMap.const _ (atV σ 0)=σ:=ContinuousMap.ext fun _=>congrArg σ (Subsingleton.elim _ _)
      exact congrArg (fun z=>p (q (atom z))) j
    funext σ
    rw [←extend_atom (diff _),d_eval,r,LinearMap.comp_assoc,e,extend_atom]
  rintro ⟨a,k,rfl⟩ c z h
  rw [change_diff,d_eval,LinearMap.comp_apply]
  exact DeligneRelativeCup.Vanishes.kill (fun _ j=>k _ (j (.single 0))) (boundary_relative D 0 h)

theorem exact_open (r:O (D:=D) g 0):∃a:X→ℂ,EqIn Dᶜ g (delta a):=by
  obtain ⟨a,e⟩:=(PureGerms.boundary r).mp rfl
  let b:=fun x:X=>if h:x∈Dᶜ then a ⟨x,h⟩ else 0
  refine ⟨b,fun σ k=>?_⟩
  have j:=congrFun e (lift σ k)
  change g σ=a ⟨_,k (.single 1)⟩-a ⟨_,k (.single 0)⟩ at j
  simpa only [delta,b,atV,dite_eq_left (k (.single 1)),dite_eq_left (k (.single 0))] using j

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

def At (x:X)(f g:Raw X n):=∃U∈𝓝 x,EqIn U f g
variable {f g h k:Raw X n}

theorem At.whole (e:f=g):At x f g:=⟨_,univ_mem,fun σ _=>congrFun e σ⟩
theorem At.symm (s:At x f g):At x g f:=by obtain ⟨U,u,t⟩:=s;exact ⟨U,u,fun y a=>(t y a).symm⟩
theorem At.trans (s:At x f g)(t:At x g h):At x f h:=by
  obtain ⟨U,u,p⟩:=s;obtain ⟨V,v,q⟩:=t
  exact ⟨_,inter_mem u v,fun σ a=>(p σ (fun i=>(a i).1)).trans (q σ (fun i=>(a i).2))⟩
theorem At.combine (s:At x f g)(t:At x h k)(φ:ℂ→ℂ→ℂ):
    At x (fun σ=>φ (f σ) (h σ)) (fun σ=>φ (g σ) (k σ)):=by
  obtain ⟨U,u,p⟩:=s;obtain ⟨V,v,q⟩:=t
  exact ⟨_,inter_mem u v,fun σ a=>congrArg₂ φ (p σ (fun i=>(a i).1)) (q σ (fun i=>(a i).2))⟩
theorem At.add (s:At x f g)(t:At x h k):At x (f+h) (g+k):=s.combine t (·+·)
theorem At.sub (s:At x f g)(t:At x h k):At x (f-h) (g-k):=s.combine t (·-·)
theorem At.scale (s:At x f g)(a:ℂ):At x (a • f) (a • g):=s.combine s (fun z _=>a*z)
theorem At.diff (s:At x f g):At x (diff f) (diff g):=by
  obtain ⟨U,u,p⟩:=s;exact ⟨U,u,p.diff⟩
theorem At.near (s:At x f g):∀ᶠy in 𝓝 x,At y f g:=by
  obtain ⟨U,u,p⟩:=s
  exact (eventually_mem_nhds_iff.mpr u).mono fun _ k=>⟨U,k,p⟩
theorem At.pull (p:C(Y,X)){y:Y}(s:At (p y) f g):At y (PureLocal.pull p f) (PureLocal.pull p g):=by
  obtain ⟨U,u,e⟩:=s
  exact ⟨_,p.continuous.continuousAt.preimage_mem_nhds u,fun σ t=>e (p.comp σ) t⟩

theorem cover (e:∀x,At x f g):∃B:Cover X X,∀σ∈B.small n,f σ=g σ:=by
  choose U u t using e
  let B:Cover X X:=⟨fun i=>interior (U i),fun _=>isOpen_interior,fun x=>⟨x,mem_interior_iff_mem_nhds.mpr (u x)⟩⟩
  refine ⟨B,fun σ j=>?_⟩
  obtain ⟨i,k⟩:=inside B j
  exact t i _ fun x=>interior_subset (k x)

theorem same {f g:Raw X (n+1)}{u v:V X (n+1)}(p:Reads f u)(q:Reads g v)(e:∀x,At x f g):u=v:=by
  obtain ⟨B,t⟩:=cover e
  exact PureCup.unique p (PureHigher.same B p.closed q.closed t q)

theorem complete {f:Raw X (n+1)}(e:∀x,At x (diff f) 0):∃g,diff g=0 ∧∀x,At x g f:=by
  obtain ⟨B,t⟩:=cover e
  obtain ⟨g,k,l⟩:=PureHigher.complete B t
  refine ⟨g,k,fun x=>?_⟩
  obtain ⟨i,m⟩:=B.covers x
  exact ⟨_,(B.isOpen i).mem_nhds m,fun σ u=>l σ (.inl ⟨i,u⟩)⟩

end SharpPeriods.PureLink
