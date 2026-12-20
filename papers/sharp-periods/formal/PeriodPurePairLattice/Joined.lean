module

public import PeriodPurePairLattice.Integral

@[expose] public section

/-! # Path connectedness and the rank of the endpoint space -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PurePairLattice
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


variable (S:System A M)

def bypass (x:X):Space M:=if t:x∈W M then ⟨x,t⟩ else
  ⟨(S.d x).anchor true,S.punctures x ((S.d x).mem true ((S.d x).here _ _))⟩

theorem agrees (x:Space M):bypass S x=x:=dite_eq_left x.prop

theorem nearby (x:X):∀ᶠy in 𝓝 x,Joined (bypass S x) (bypass S y):=by
  let D:=S.d x
  filter_upwards [D.c.open_target.mem_nhds (S.patch x).mem] with y v
  by_cases e:y=x
  · subst y;exact Joined.refl _
  have t:y∈D.U:=by rw [(S.patch x).set_U];exact ⟨v,e⟩
  have u:=S.punctures x t
  rw [show bypass S y=⟨y,u⟩ from agrees S ⟨y,u⟩]
  by_cases i:x∈W M
  · rw [show bypass S x=⟨x,i⟩ from agrees S ⟨x,i⟩]
    have k:IsPathConnected D.full:=by
      rw [Disk.full,←D.c.image_source_eq_target]
      have r:Convex ℝ D.c.source:=by rw [D.source];exact convex_ball _ _
      exact (r.isPathConnected ⟨_,D.src⟩).image' D.c.continuousOn
    exact ((k.joinedIn x (S.patch x).mem y v).mono (S.outside i)).joined_subtype
  rw [bypass,dite_eq_right i]
  exact ((D.joined.joinedIn _ (D.mem true (D.here _ _)) y t).mono (S.punctures x)).joined_subtype

include S in
theorem paths [ConnectedSpace X]:PathConnectedSpace (Space M):=by
  refine ⟨Nonempty.map (bypass S) inferInstance,fun x y=>?_⟩
  let Q:Set X:={z |Joined x (bypass S z)}
  have t (z:X):∀ᶠw in 𝓝 z,w∈Q↔z∈Q:=
    (nearby S z).mono fun _ k=>⟨fun r=>r.trans k.symm,fun r=>r.trans k⟩
  have u:IsOpen Q:=isOpen_iff_mem_nhds.mpr fun z e=>(t z).mono fun _ k=>k.mpr e
  have v:IsOpen Qᶜ:=isOpen_iff_mem_nhds.mpr fun z e=>(t z).mono fun _ k t=>e (k.mp t)
  have i:Joined x (bypass S x):=by rw [agrees]
  have j:Joined x (bypass S y):=isPreconnected_univ.subset_isClopen ⟨isOpen_compl_iff.mp v,u⟩
    ⟨x.val,mem_univ _,i⟩ (mem_univ y.val)
  rwa [agrees] at j

end SharpPeriods.PurePairLattice
end

noncomputable section
open Set Function CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PurePairLattice
open Cycles.Chains Cycles.Transport RelativeBetti
open DeligneRelativeCup (V Reads strip)
open PureCup (Raw Integral)
open Kronecker
variable {X : TopCat.{0}} {n : ℕ} (U:Set X)

open DeligneEndpoints (Connected class_ constant read killed representative computes)
abbrev Endpoints:=DeligneEndpoints.K U
variable (h:Connected U)(o:U)

def entry:Endpoints U →ₗ[ℂ] ({x:U //x≠o}→ℂ):=
  LinearMap.pi fun j=>(LinearMap.proj (o,j.val)).comp (read U h)

theorem endpoints [DiscreteTopology U]:Bijective (entry U h o):=by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x e
    obtain ⟨g,a,t⟩:=DeligneEndpoints.representative U x
    apply Subtype.ext
    rw [←t]
    apply killed U g a (g o)
    intro y hy
    let j:U:=⟨y,hy⟩
    by_cases k:j=o
    · exact congrArg (fun r:U=>g r) k
    exact sub_eq_zero.mp ((computes U h x a t o j).symm.trans (congrFun e ⟨j,k⟩))
  intro f
  let g:X→ℂ:=fun x=>if e:x∈U then if k:(⟨x,e⟩:U)≠o then f ⟨⟨x,e⟩,k⟩ else 0 else 0
  have z:g o=0:=by simp [g,o.prop]
  have p (x:{x:U//x≠o}):g x.val=f x:=by simp [g,x.val.prop,x.prop]
  let c:=constant U g
  let v:Endpoints U:=⟨class_ U g c,DeligneEndpoints.mem g c⟩
  refine ⟨v,funext fun x=>?_⟩
  change read U h v (o,x.val)=_
  rw [computes U h v c rfl,z,p,sub_zero]

include h in
theorem rank [DiscreteTopology U][Fintype U]:Module.finrank ℂ (Endpoints U)=Fintype.card U-1:=by
  rcases isEmpty_or_nonempty U with a|r
  · have:= (DeligneEndpoints.injective U h).subsingleton
    rw [Module.finrank_zero_of_subsingleton];simp
  obtain ⟨o⟩:=r
  let E:=LinearEquiv.ofBijective _ (endpoints U h o)
  rw [E.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_subtype_compl]
  simp

end SharpPeriods.PurePairLattice
