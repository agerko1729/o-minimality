module

public import PeriodPureIndex.Pair

@[expose] public section

/-! # The integral image of all meridian periods -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureIndex
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


open Disk (unitPeriod unitPeriod_ne_zero)
open RelativeBetti (lattice)

variable {l n:ℤ} {p q:X→ℤ}

variable [T2Space X] [CompactSpace X][PreconnectedSpace X]

theorem any (A:Atlas X)(x y:X):Can A x y:=by
  let Q: Set X:={y| Can A x y}
  have p (z:X):∀ᶠw in 𝓝 z,w∈Q ↔ z∈Q:=by
    obtain ⟨c⟩:=cut A z
    filter_upwards [c.d.c.open_target.mem_nhds c.d.mem] with w h
    have l:=move c h
    exact ⟨fun k=>Can.trans k l.symm,fun k=>Can.trans k l⟩
  have u:IsOpen Q:=isOpen_iff_mem_nhds.mpr fun z e=>(p z).mono fun _ k=>k.mpr e
  have v:IsOpen Qᶜ:=isOpen_iff_mem_nhds.mpr fun z e=>(p z).mono fun _ k t=>e (k.mp t)
  exact isPreconnected_univ.subset_isClopen ⟨isOpen_compl_iff.mp v,u⟩ ⟨x,mem_univ x,Can.refl A x⟩ (mem_univ y)

theorem realize (A:Atlas X)(M:Finset X)(p:X→ℤ)(t:∀x∈W M,p x=0)(h:∑i∈M,p i=0):Achieves A p:=by
  rcases M.eq_empty_or_nonempty with k|⟨y,_⟩
  · rw [show p=0 from funext fun x=>t x (by simp [W,k])];exact achieves A
  have q (T:Finset X): Achieves A (∑x∈T, p x • (point x-point y)):=by
    induction T using Finset.induction_on with
    | empty=>rw [Finset.sum_empty];exact achieves A
    | insert x T e ih=>rw [Finset.sum_insert e];exact (Achieves.scale (any A y x) _).add ih
  have r:=q M
  simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,h,zero_smul,sub_zero] at r
  have b:p=∑x∈M,p x • point x:=by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,point,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
    by_cases n:z∈M
    · exact (ite_eq_left n).symm
    rw [ite_eq_right n,t z n]
  rwa [←b] at r

theorem exactImage (S:System A M)(d:M→ℤ):
    (∃u∈lattice (P (Space M)) 1,∀x,S.periods u x=(d x:ℂ)) ↔ ∑i,d i=0:=by
  constructor
  · rintro ⟨u,_,b⟩
    have i:=PureResidues.total S u
    simpa only [b,←Int.cast_sum,Int.cast_eq_zero] using i
  intro h
  let p:=fun x=>if e:x∈M then d ⟨x,e⟩ else 0
  have t:∀x∈W M,p x=0:=fun _ e=>dite_eq_right e
  have b (i:M):p i=d i:=dite_eq_left i.prop
  have g:∑i∈M,p i=0:=by rw [←Finset.sum_coe_sort];simpa only [b] using h
  obtain ⟨u,l,k⟩:=integral t (realize A M p t g) S
  exact ⟨u,l,fun x=>by rw [k,b]⟩

end SharpPeriods.PureIndex
end

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureIndex
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


open Disk (unitPeriod unitPeriod_ne_zero)
open RelativeBetti (lattice)

theorem separates {g h:Raw X 0}{u:V X 0}(s:Reads g u)(t:Reads h u):g=h:=by
  funext σ
  obtain ⟨v,e⟩:=((Cochains.cycle_iff _).mpr (show fullBoundary X 0 (atom σ)=0 from rfl)).represents
  rw [←extend_atom g σ,←extend_atom h σ,s _ _ e,t _ _ e]

theorem closed_one :diff (1:Raw X 0)=0:=by funext σ;rw [two];exact sub_self _
theorem not_zero [Nonempty X] {u:V X 0}(h:Reads 1 u):u≠0:=by
  rintro rfl
  obtain ⟨x⟩:=(inferInstance:Nonempty X)
  exact one_ne_zero (congrFun (separates h PureCup.zero) (ContinuousMap.const _ x))

def component (x:X):Raw X 0:=fun σ=>if Joined x (σ default) then 1 else 0
theorem component_closed (x:X):diff (component x)=0:=by
  funext σ
  rw [two]
  have j:= (PathConnectedSpace.joined (front 0 default) (front 1 default)).map σ.continuous
  have b:Joined x (face σ 0 default) ↔Joined x (face σ 1 default):=⟨fun t=>t.trans j,fun t=>t.trans j.symm⟩
  simp only [component,b,sub_self,Pi.zero_apply]

theorem inhabited (v:Module.finrank ℂ (V X 0)=1):Nonempty X:=by
  by_contra n
  have h (u:V X 0):u=0:=by
    obtain ⟨f,k⟩:=exists_rep u
    have t:f=0:=funext fun σ=>False.elim (n ⟨σ default⟩)
    rw [t] at k
    exact PureCup.unique k PureCup.zero
  have:Subsingleton (V X 0):=⟨fun a b=>(h a).trans (h b).symm⟩
  have:=Module.finrank_zero_of_subsingleton (R:=ℂ) (M:=V X 0)
  omega

theorem connected(v:Module.finrank ℂ (V X 0)=1):PathConnectedSpace X:=by
  have:=inhabited v
  refine ⟨inferInstance,fun x y=>?_⟩
  obtain ⟨u,h⟩:=exists_class (X:=X) closed_one
  have z:ℂ ∙ u=⊤:=(finrank_eq_one_iff_of_nonzero u (not_zero h)).mp v
  obtain ⟨w,k⟩:=exists_class (component_closed x)
  obtain ⟨t,rfl⟩:=Submodule.mem_span_singleton.mp (show w∈ℂ ∙ u from z.ge Submodule.mem_top)
  have e:=separates k (h.smul t)
  have p (r:X):(if Joined x r then 1 else 0)=t*(1:ℂ):=congrFun e (ContinuousMap.const _ r)
  have f: (1:ℂ)=(if Joined x y then 1 else 0):=by
    simpa only [ite_eq_left (Joined.refl x)] using (p x).trans (p y).symm
  by_contra! h'
  exact one_ne_zero (f.trans (ite_eq_right h'))

end SharpPeriods.PureIndex
