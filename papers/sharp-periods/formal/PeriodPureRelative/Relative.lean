module

public import PeriodPureEndpoint
public import PeriodPureRamified
public import PeriodPureUniqueness
public import PeriodDeligneEndpoints
public import PeriodDeligneFiniteMarks
public import PeriodDeligneGradedPolarization

@[expose] public section

/-! # Relative integration of the logarithmic cocycle -/

noncomputable section
open CategoryTheory Function Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureRelative
open PureMarks PureLogarithm PureCup PureDisk PureGerms DeligneGeometry DeligneRelativeCup
open Cycles.Transport (pair)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {A:Atlas X} {M:Finset X} (N:Set Y) (e:Y≃ₜSpace M)

abbrev V:=DeligneRelativeCup.V N 1
abbrev L:=lattice (pair N) 1
abbrev equiv:=PureComplement.bettiEquiv (U:=Y) (T:=Space M) e 1
abbrev projection:V N→ₗ[ℂ]H M:=(equiv e).symm.toLinearMap.comp (strip N 1)
abbrev embedding:C(Y,X):=(i (W M)).comp e
abbrev take (f:Raw X 1):=PureLocal.pull (embedding e) f
abbrev Reads (f:Raw X 1)(v:V N):=DeligneRelativeCup.Reads (take e f) v

theorem integral:MapsTo (projection N e) (L N) (PureOpen.L (Space M)):=by
  intro x hx
  apply (PureComplement.integral (U:=Y) (T:=Space M) e 1 _).mp
  change equiv e ((equiv e).symm (strip N 1 x))∈_
  rw [LinearEquiv.apply_symm_apply]
  exact RelativeBetti.integral_pull _ _ hx

theorem kernel:(projection N e).ker=(strip N 1).ker:=by
  ext x
  exact (equiv e).symm.map_eq_zero_iff

theorem onto [DiscreteTopology N]:Surjective (projection N e):=
  (equiv e).symm.surjective.comp (DeligneFiniteMarks.surjective (empty_subset N))

variable {N e} {f g:Raw X 1}{u v:V N}
open Cycles.Chains (ext_atoms)
local notation "extend" => Cycles.Chains.extend

theorem Reads.unique (h:Reads N e f u)(k:Reads N e f v):u=v:=by
  apply LinearMap.ext
  intro z
  obtain ⟨c,hc⟩:=Cycles.Chains.representative N 1 z
  exact (h c z hc).symm.trans (k c z hc)

theorem Reads.add (h:Reads N e f u)(k:Reads N e g v):Reads N e (f+g) (u+v):=by
  have l:extend (take e (f+g))=extend (take e f)+extend (take e g):=ext_atoms fun σ=>by simp; rfl
  intro c z a
  rw [l,LinearMap.add_apply,h c z a,k c z a];rfl

theorem Reads.scale (h:Reads N e f u)(t:ℂ):Reads N e (t • f) (t • u):=by
  have l:extend (take e (t • f))=t • extend (take e f):=ext_atoms fun σ=>by simp; rfl
  intro c z a
  rw [l,LinearMap.smul_apply,h c z a];rfl

theorem Reads.lower (h:Reads N e f u):ReadsIn M f (projection N e u):=by
  have k:=PureGerms.read (X:=Y) (Y:=Space M) e.symm (DeligneRelativeCup.Reads.absolute h)
  have j:PureLocal.pull (X:=Y) (Y:=Space M) e.symm (take e f)=raw (W M) f:=by
    funext σ
    apply congrArg f
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply (σ x))
  rwa [j] at k

end SharpPeriods.PureRelative
end

noncomputable section
open CategoryTheory Function Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureRelative
open PureMarks PureLogarithm PureCup PureDisk PureGerms DeligneGeometry DeligneRelativeCup
open Cycles.Transport (pair)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {A:Atlas X} {M:Finset X} (N:Set Y) (e:Y≃ₜSpace M)

variable (A)

def flag:Submodule ℂ (V N) where
  carrier:={u|∃f,Reads N e f u∧ Log A M f}
  zero_mem':=by
    refine ⟨0,?_,?_⟩
    · intro c z h
      have l:Cycles.Chains.extend (take e 0)=0:=Cycles.Chains.ext_atoms fun σ=>by simp; rfl
      rw [l];rfl
    exact raw_ambient (fun _=>⟨fun _=>0,analyticAt_const,univ,univ_mem,fun _ _=>by simp [PureDisk.delta]⟩)
  add_mem':=fun ⟨_,h,k⟩ ⟨_,j,l⟩=>⟨_,Reads.add h j,PureUniqueness.add k l⟩
  smul_mem':=fun a _ ⟨_,h,k⟩=>⟨_,Reads.scale h a,PureUniqueness.scale k a⟩

variable {A} {f:Raw X 1}

theorem vanishes [DiscreteTopology N](j:Log A M f):Vanishes N (take e f):=by
  intro σ hσ
  let t:C(Cycles.Chains.Delta 1,N):=⟨fun i=>⟨σ i,hσ i⟩,σ.continuous.subtype_mk _⟩
  let x:=σ (.single 0)
  have k (i):σ i=x:=congrArg Subtype.val (PreconnectedSpace.constant inferInstance t.continuous)
  obtain ⟨v,z,a,_,q⟩:=j (embedding e x)
  have w:embedding e x∈W M:=(e x).prop
  rw [z w] at q
  obtain ⟨T,hT,d⟩:=q.self_of_nhds w
  have b:=d ((embedding e).comp σ) (fun i=>by rw [ContinuousMap.comp_apply,k];exact mem_of_mem_nhds hT)
  change f ((embedding e).comp σ)=0
  rw [b,delta,show atV ((embedding e).comp σ) 1=atV ((embedding e).comp σ) 0 from congrArg (embedding e) (k _),sub_self]

theorem read [DiscreteTopology N]{u:H M}(h:ReadsIn M f u)(k:Log A M f):
    ∃v:V N,Reads N e f v ∧ projection N e v=u:=by
  have p:PureCup.Reads (take e f) (equiv e u):=PureGerms.read (X:=Space M) (Y:=Y) e (f:=raw (W M) f) (u:=u) h
  obtain ⟨v,t⟩:=DeligneRelativeCup.exists_class _ p.closed (vanishes N e k)
  exact ⟨v,t,PureCup.unique (Reads.lower t) h⟩

theorem image [DiscreteTopology N]:(flag A N e).map (projection N e)=PureLogarithm.flag A M:=by
  apply le_antisymm
  · rintro _ ⟨v,⟨f,h,k⟩,rfl⟩;exact ⟨f,Reads.lower h,k⟩
  rintro u ⟨f,h,k⟩
  obtain ⟨v,t,d⟩:=read N e h k
  exact ⟨v,⟨f,t,k⟩,d⟩

theorem faithful [CompactSpace X][T2Space X]:Disjoint (flag A N e) (projection N e).ker:=by
  apply Submodule.disjoint_def.mpr
  rintro u ⟨f,h,k⟩ t
  have b:=Reads.lower h
  rw [show projection N e u=0 from t] at b
  have a:=PureUniqueness.zero (select A M).some b k
  have q:take e f=0:=congrArg (PureLocal.pull (X:=Space M) (Y:=Y) e) a
  apply h.unique
  intro c z l
  have w:Cycles.Chains.extend (take e f)=0:=Cycles.Chains.ext_atoms fun σ=>by simp [q]
  rw [w];rfl

end SharpPeriods.PureRelative
