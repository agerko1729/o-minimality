module

public import PeriodPureLink.Local

@[expose] public section

/-! # Relative and open cocycles determine a unique cup product -/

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

def Vanish (D:Set X)(f:Raw X 1):=∀x∈D,At x f 0
theorem Vanish.add (h:Vanish D f)(k:Vanish D g):Vanish D (f+g):=fun _ i=>by
  simpa only [add_zero] using (h _ i).add (k _ i)
theorem Vanish.sub (h:Vanish D f)(k:Vanish D g):Vanish D (f-g):=fun _ i=>by
  simpa only [sub_zero] using (h _ i).sub (k _ i)
theorem Vanish.scale (h:Vanish D f)(s:ℂ):Vanish D (s • f):=fun _ i=>by
  simpa only [smul_zero] using (h _ i).scale s

theorem At.mul (h:At x f f')(k:At x g g'):At x (B f g) (B f' g'):=by
  obtain ⟨U,u,p⟩:=h;obtain ⟨T,w,q⟩:=k
  refine ⟨_,inter_mem u w,fun σ i=>?_⟩
  rw [PureCup.prod_eq,PureCup.prod_eq,p _ (face_in (fun j=>(i j).1) 2),q _ (face_in (fun j=>(i j).2) 0)]

theorem At.product (h:At x f 0)(g:Raw X 1):At x (B f g) 0:=by
  simpa only [map_zero,LinearMap.zero_apply] using h.mul (g:=g) (At.whole rfl)
theorem At.closed {h:Raw X n}(e:At x h 0):At x (PureCup.diff h) 0:=by
  rw [←(zero (X:=X) (n:=n)).closed];exact e.diff

def Product (f g:Raw X 1)(t:V X 2):=∃h,Reads h t ∧∀x,At x h (B f g)
def Joint {D:Set X}(u:Rel D)(v:Open D)(t:V X 2):=∃f g,R f u∧Vanish D f∧O g v∧Product f g t

theorem product (d:IsClosed D)(h:R f u)(k:Vanish D f)(l:O g v):∃t,Product f g t:=by
  have b:In Dᶜ (B f g):=In.iff.mpr (PureCup.closed (PureGerms.read (i Dᶜ) h.absolute).closed l.closed)
  have e (x:X):At x (diff (B f g)) 0:=by
    by_cases t:x∈D
    · exact ((k x t).product _).closed
    exact ⟨Dᶜ,d.isOpen_compl.mem_nhds t,b⟩
  obtain ⟨r,s,p⟩:=complete e
  obtain ⟨z,j⟩:=exists_class s
  exact ⟨z,r,j,p⟩

theorem baseIn (h:In D g):EqIn D (diff (base a g)) (B (delta a) g):=by
  refine PureHigher.eq_iff.mpr ?_
  funext σ
  exact base_formula (a:=a ∘ i D) (f:=delta (a ∘ i D)) (U:=univ) (fun _ _=>rfl) (In.iff.mp h) (σ:=σ) fun _=>mem_univ _

theorem right (h:diff f=0)(a:X→ℂ):Reads (B f (delta a)) 0:=by
  obtain ⟨u,k⟩:=exists_class h
  have j:Reads (B f (delta a)) (cup X u 0):=reads k (coboundary a)
  rwa [map_zero] at j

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

theorem vanish_at (h:At x (delta a) 0)(l:PurePotential.BasisAt x)(k:a x=0):∀ᶠy in 𝓝 x,a y=0:=by
  obtain ⟨U,u,p⟩:=h
  filter_upwards [reaches u l] with y hy
  obtain ⟨σ,t,r,s⟩:=hy
  have j:=p σ t
  rwa [delta,r,k,s,sub_zero] at j

theorem base_zero (e:∀ᶠy in 𝓝 x,a y=0):At x (base a g) 0:=by
  refine ⟨_,e,fun σ l=>?_⟩
  rw [base,show a (atV σ 0)=0 from l (.single 0),zero_mul,Pi.zero_apply]

theorem left (c:IsClosed D)(p:∀x∈D,PurePotential.BasisAt x)(k:Vanish D (delta a))
    (l:∀x∈D,a x=0)(r:O g v)(x:X):At x (B (delta a) g) (diff (base a g)):=by
  by_cases m:x∈D
  · exact ((k x m).product g).trans (base_zero (vanish_at (k x m) (p x m) (l x m))).closed.symm
  exact ⟨_,c.isOpen_compl.mem_nhds m,fun σ t=>(baseIn (In.iff.mpr r.closed) σ t).symm⟩

theorem replace (c:IsClosed D)(k:Vanish D f)(l:EqIn Dᶜ g g')(x:X):At x (B f g) (B f g'):=by
  by_cases m:x∈D
  · exact ((k x m).product _).trans ((k x m).product _).symm
  exact (At.whole rfl).mul ⟨_,c.isOpen_compl.mem_nhds m,l⟩

theorem unique (c:IsClosed D)(p:∀x∈D,PurePotential.BasisAt x)
    (h:Joint u v t)(j:Joint u v t'):t=t':=by
  obtain ⟨f,g,k,l,m,r,s,w⟩:=h
  obtain ⟨f',g',k',l',m',r',s',w'⟩:=j
  obtain ⟨a,ha,e⟩:=exact_rel.mp (show R (D:=D) (f-f') 0 from sub_self u ▸ k.sub k')
  obtain ⟨b,hb⟩:=exact_open (show O (D:=D) (g-g') 0 from sub_self v ▸ m.sub m')
  have d:Reads (diff (base a g)+B f' (delta b)) 0:=by
    have v:Reads (diff (base a g)) 0:=(exact_iff _).mpr ⟨_,rfl⟩
    simpa only [zero_add] using v.add (right k'.closed b)
  refine sub_eq_zero.mp (same (s.sub s') d fun x=>?_ )
  have i: B f g-B f' g'=B (delta a) g+B f' (g-g'):=by
    rw [←e,map_sub,LinearMap.sub_apply,map_sub,sub_add_sub_cancel]
  have t'':At x (r-r') (B (delta a) g+B f' (g-g')):=i ▸ (w x).sub (w' x)
  exact t''.trans ((left c p (e ▸ l.sub l') ha m x).add (replace c l' hb x))

end SharpPeriods.PureLink
