module

public import PeriodPureLinkHodge.Primitive

@[expose] public section

/-! # Isotropy of the relative and logarithmic Hodge steps -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkHodge
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

open PureMarks (W Space ReadsIn)

open PureLogarithm (Regular density Integrates LogForm center pivot middle)
variable {p q c l s:X→ℂ}

theorem patch_edges [CompactSpace X][RegularSpace X](h:X→Raw X 1)(e:∀x,∀ᶠy in 𝓝 x,At y (h x) (h y)):
    ∃g,∀x,At x g (h x):=by
  have k (x:X):∃U∈𝓝 x,IsClosed U∧∀y∈U,At y (h x) (h y):=
    exists_mem_nhds_isClosed_subset (e x)
  choose U u t q using k
  obtain ⟨s,r⟩:=isCompact_univ.elim_finite_subcover (fun x=>interior (U x)) (fun _=>isOpen_interior)
    (fun x _=>mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (u x)⟩)
  let g:Raw X 1:=fun σ=>if p:∃y:s,σ∈within (U y) 1 then h p.choose σ else 0
  refine ⟨g,fun x=>?_⟩
  have l (i:s):∃T∈𝓝 x,∀σ∈within T 1,σ∈within (U i) 1→h i σ=h x σ:=by
    by_cases n:x∈U i
    · obtain ⟨T,v,j⟩:=q i x n
      exact ⟨T,v,fun σ a _=>j σ a⟩
    exact ⟨_,(t i).isOpen_compl.mem_nhds n,fun _ a b=>(a (.single 0) (b (.single 0))).elim⟩
  choose T w j using l
  obtain ⟨i,b,a⟩:=mem_iUnion₂.mp (r (mem_univ x))
  have f:∀ᶠy in 𝓝 x,∀i:s,y∈T i:=Filter.eventually_all.mpr w
  refine ⟨_,inter_mem (mem_interior_iff_mem_nhds.mp a) f,fun σ v=>?_⟩
  have p:∃z:s,σ∈within (U z) 1:=⟨⟨i,b⟩,fun y=>(v y).1⟩
  exact (dite_eq_left p).trans (j _ σ (fun y=>(v y).2 _) p.choose_spec)

end SharpPeriods.PureLinkHodge
end

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkHodge
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

open PureMarks (W Space ReadsIn)

open PureLogarithm (Regular density Integrates LogForm center pivot middle)
variable {p q c l s:X→ℂ}

variable [CompactSpace X] [T2Space X]{u:Rel (M:Set X)}{v:Open (M:Set X)}

theorem isotropic (hf:R f u)(f':Has A f)(hg:ReadsIn M g v)(g':PureLogarithm.Log A M g):
    (curve S).cup u v=0:=by
  choose p hp z k using normalize f'
  obtain ⟨b,c,i,t⟩:=PureLogarithm.characterization.mp g'
  choose l w using fun x=>primitive (hp x) (z x) t
  obtain ⟨a,e,_⟩:=patch S (fun x=>p x)
  have m (x:X)(j:x∈M):p x=ᶠ[𝓝 x]a:=(e ⟨x,j⟩).symm
  have y:R (D:=(M:Set X)) (delta a) 0:=exact_rel.mpr ⟨a,fun x j=>((m x j).eq_of_nhds).symm.trans (z x),rfl⟩
  have f'':R (f-delta a) u:=by simpa only [sub_zero] using hf.sub y
  have s:Vanish M (f-delta a):=by
    intro x j
    obtain ⟨U,r,n⟩:= (k x).vary (m x j)
    exact ⟨U,r,fun σ q=>sub_eq_zero.mpr (n σ q)⟩
  let h:=fun x=>edge g a (p x) (l x)
  have o (x:X):∀ᶠy in 𝓝 x,At y (h x) (h y):=by
    filter_upwards [w x,(k x).continue,(PureMarks.opens (M.erase x)).mem_nhds (by simp [W])] with y d n j
    by_cases r:y=x
    · subst y;exact At.whole rfl
    have u':y∈W M:=fun q=>j (Finset.mem_erase.mpr ⟨r,q⟩)
    exact agrees i u' n (k y) (d u') ((w y).self_of_nhds u')
  obtain ⟨q,q'⟩:=patch_edges h o
  exact (curve S).eq ⟨_,g,f'',s,hg,diff q,(exact_iff _).mpr ⟨q,rfl⟩,
    fun x=>(q' x).diff.trans (differential (In.iff.mpr hg.closed) (k x) (m x))⟩

structure Claims :Prop where
  isotropic :∀{X:TopCat.{0}}[CompactSpace X][T2Space X]{A:Atlas X}{M:Finset X}(S:System A M)
    (u:Rel (M:Set X))(v:Open (M:Set X))(f:Raw X 1),
    R f u→Has A f→v∈PureLogarithm.flag A M→(curve S).cup u v=0

theorem verified :Claims where
  isotropic S _ _ _ hf f' k:=by obtain ⟨_,a,b⟩:=k;exact isotropic S hf f' a b

end SharpPeriods.PureLinkHodge
