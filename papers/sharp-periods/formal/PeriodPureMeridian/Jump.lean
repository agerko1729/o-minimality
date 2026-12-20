module

public import PeriodPureMeridian.Sectors

@[expose] public section

/-! # Exactness on a punctured disk detected by the meridian period -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}

theorem constant {S T U:Set X} (c:IsPathConnected U)(s:U⊆S)(t:U⊆T)
    {a b:X→ℂ} (u:Pulls f a S) (v:Pulls f b T) {y z:X}(hy:y∈U)(hz:z∈U):
    a y-b y=a z-b z:=by
  obtain ⟨σ,hσ,j,k⟩:=path (c.joinedIn z hz y hy)
  have h:delta a σ=delta b σ:=(u σ fun i=>s (hσ i)).symm.trans (v σ fun i=>t (hσ i))
  rwa [delta,delta,j,k,sub_eq_sub_iff_sub_eq_sub] at h

namespace Disk
variable (D:Disk X)

theorem edge_exists (b):∃σ∈within (D.side b).target 1,
    atV σ 0=D.anchor false ∧ atV σ 1=D.anchor true:=
  path ((D.connected b).joinedIn _ (D.here _ _) _ (D.here _ _))

def edge (b:Bool):Simp X 1:=(D.edge_exists b).choose
theorem inside (b):D.edge b∈within (D.side b).target 1:=(D.edge_exists b).choose_spec.1
theorem ends (b):atV (D.edge b) 0=D.anchor false ∧ atV (D.edge b) 1=D.anchor true:=
  (D.edge_exists b).choose_spec.2

def read :Raw X 1→ₗ[ℂ]ℂ where
  toFun f:=f (D.edge true)-f (D.edge false)
  map_add' _ _:=add_sub_add_comm ..
  map_smul' c f:=(mul_sub c (f (D.edge true)) (f (D.edge false))).symm

theorem evaluate {a:X→ℂ}{b:Bool}(h:Pulls f a (D.side b).target):f (D.edge b)=a (D.anchor true)-a (D.anchor false):=by
  rw [h _ (D.inside b),delta,(D.ends b).1,(D.ends b).2]

theorem trivial {a:X→ℂ}(h:Pulls f a D.U):D.read f=0:=by
  have k (b):Pulls f a (D.side b).target:=fun σ t=>h σ fun i=>D.mem b (t i)
  change f (D.edge true)-f (D.edge false)=0
  rw [evaluate _ (k true),evaluate _ (k false),sub_self]

theorem classification (h:ClosedIn D.U f) :D.read f=0 ↔ ∃a:X→ℂ,Pulls f a D.U:=by
  refine ⟨fun q=>?_,fun ⟨a,t⟩=>D.trivial t⟩
  obtain ⟨p,v⟩:=primitive (D.star true) (h.mono (D.mem true))
  obtain ⟨s,t⟩:=primitive (D.star false) (h.mono (D.mem false))
  let b:=p (D.anchor true)-s (D.anchor true)
  have k (j):p (D.anchor j)-s (D.anchor j)=b:=by
    cases j
    · change f (D.edge true)-f (D.edge false)=0 at q
      rw [evaluate _ v,evaluate _ t] at q
      dsimp only [b];linear_combination -q
    rfl
  let a:=fun y=>if y∈(D.side true).target then p y else s y+b
  have w {y:X}(hy:y∈(D.side false).target):a y=s y+b:=by
    dsimp only [a]
    split
    next hy'=>
      obtain ⟨j,l⟩:=D.split hy' hy
      have e:=constant (D.region j) (D.common j true) (D.common j false) v t l (D.vert j)
      exact sub_eq_iff_eq_add'.mp (e.trans (k j))
    rfl
  refine ⟨a,pulls h fun y hy=>?_⟩
  rw [←D.cover] at hy
  rcases hy with u|u
  · exact Near.vary ⟨_,(D.side true).open_target.mem_nhds u,v⟩
      (Filter.mem_of_superset ((D.side true).open_target.mem_nhds u) fun _ l=>(ite_eq_left l).symm)
  refine Near.change ⟨_,(D.side false).open_target.mem_nhds u,t⟩ ?_
  filter_upwards [(D.side false).open_target.mem_nhds u] with z hz
  rw [w hz,w u];ring

end Disk
end SharpPeriods.PureMeridian
