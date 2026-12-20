module

public import PeriodPureLink

@[expose] public section

/-! # Relative representatives near a compact marking -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkMotion
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

def Local (D:Set X)(f:Raw X 1):=∀x∈D,∃a,Near f x a
def Relative (D:Set X)(f:Raw X 1)(x:X)(a:X→ℂ):=
  ∀ᶠy in 𝓝 x,Near f y a ∧ (y∈D→a y=0)

theorem normalize (r:R f u)(p:∀x:D,PurePotential.BasisAt x)
    (t:Local D f)(x:D):∃a,Relative D f x a:=by
  obtain ⟨a,h⟩:=t x x.prop
  let b:=fun y=>a y-a x
  have l:Near f x b:=h.change (.of_forall fun y=>by dsimp [b];ring)
  refine ⟨b,l.continue.and ?_⟩
  rw [←eventually_nhdsWithin_iff,←eventually_nhds_subtype_iff D x]
  have k:raw D f=0:=PureHigher.eq_iff.mp r.vanishes
  have d:Near (X:=Part D) (raw D f) x (b ∘ i D):=l.map (i D)
  have e:At (X:=Part D) x (delta (b ∘ i D)) 0:=by
    rw [←k];exact At.symm d
  exact vanish_at e (p x) (sub_self _)

variable [RegularSpace X](k:IsCompact D)(l:∀x∈D,PurePotential.BasisAt x)

include k l in
theorem global (q:∀x:D,∃a,Relative D f x a):∃a,∀x∈D,Near f x a ∧ a x=0:=by
  choose b t using q
  have m (x:D):∃U∈𝓝 (x:X),IsClosed U ∧∀y∈U,Near f y (b x)∧(y∈D→b x y=0):=
    exists_mem_nhds_isClosed_subset (t x)
  choose U u c s using m
  have o:D⊆⋃x,interior (U x):=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (u ⟨x,hx⟩)⟩
  obtain ⟨T,d⟩:=k.elim_finite_subcover _ (fun _=>isOpen_interior) o
  let a:=fun y:X=>if e:∃x:T,y∈U x then b e.choose y else 0
  refine ⟨a,fun x hx=>?_⟩
  obtain ⟨i,j,w⟩:=mem_iUnion₂.mp (d hx)
  obtain ⟨n,h⟩:=s i x (interior_subset w)
  have r:∀ᶠy in 𝓝 x,∀z:T,y∈U z→b z y=b i y:=by
    apply Filter.eventually_all.mpr
    intro z
    by_cases h':x∈U z
    · obtain ⟨p,m⟩:=s z x h'
      filter_upwards [p.same n (l x hx)] with y v _
      rw [m hx,h hx,sub_self,sub_eq_zero] at v
      exact v
    filter_upwards [(c z).isOpen_compl.mem_nhds h'] with y v e
    exact (v e).elim
  have e:a=ᶠ[𝓝 x] b i:=by
    filter_upwards [r,mem_interior_iff_mem_nhds.mp w] with y p v
    have m:∃z:T,y∈U z:=⟨⟨i,j⟩,v⟩
    rw [show a y=b m.choose y from dite_eq_left m]
    exact p _ m.choose_spec
  exact ⟨n.vary e.symm,e.eq_of_nhds.trans (h hx)⟩

end SharpPeriods.PureLinkMotion
end

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkMotion
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

def Potentials (X:TopCat.{0}):=∀f:Raw X 1,diff f=0→∀x:X,∃a,Near f x a

theorem atlas (A:Atlas X):Potentials X:=by
  intro f h x
  obtain ⟨d,_⟩:=PureMarks.small A x univ_mem
  obtain ⟨a,k⟩:=PureDisk.primitive (by rw [d.toDisk.source];exact convex_ball _ _) d.toDisk.src (ClosedIn.global h _)
  exact ⟨a,_,d.c.open_target.mem_nhds d.mem,k⟩

theorem Potentials.pull (p:C(Y,X))(t:Potentials X)(k:Function.Surjective (map p 1)):Potentials Y:=by
  intro g h y
  obtain ⟨v,r⟩:=exists_class h
  obtain ⟨u,rfl⟩:=k v
  obtain ⟨f,s⟩:=exists_rep u
  obtain ⟨a,j⟩:=(PureGerms.boundary (r.sub (read p s))).mp (sub_self _)
  obtain ⟨b,i⟩:=t f s.closed (p y)
  have z:Near (PureLocal.pull p f) y (b ∘ p):=i.map p
  have l:Near (g - PureLocal.pull p f) y a:=j.symm ▸ Near.global a y
  exact ⟨a+b ∘ p,by simpa only [sub_add_cancel] using l.add z⟩

theorem supported [RegularSpace X](d:IsCompact D)(t:∀x∈D,PurePotential.BasisAt x)
    (p:∀x:D,PurePotential.BasisAt x)(r:R f u)(e:Local D f):Supported u:=by
  obtain ⟨a,k⟩:=global d t (normalize r p e)
  have l:R (D:=D) (delta a) 0:=exact_rel.mpr ⟨a,fun x hx=>(k x hx).2,rfl⟩
  refine ⟨f-delta a,by simpa only [sub_zero] using r.sub l,fun x hx=>?_⟩
  obtain ⟨U,v,w⟩:=(k x hx).1
  exact ⟨U,v,fun σ j=>sub_eq_zero.mpr (w σ j)⟩

theorem compact [RegularSpace X](c:IsClosed D)(d:IsCompact D)(t:∀x∈D,PurePotential.BasisAt x)
    (p:∀x:D,PurePotential.BasisAt x)(q:Potentials X):Pairing D:=by
  refine ⟨c,t,fun u=>?_⟩
  obtain ⟨f,r⟩:=DeligneRelativeCup.exists_rep u
  exact supported d t p r (fun x _=>q f r.closed x)

end SharpPeriods.PureLinkMotion
