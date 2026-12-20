module

public import PeriodPureLink.Pairing

@[expose] public section

/-! # Cup product between a finite marking and its open complement -/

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

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

theorem isolate (x:M):∀ᶠy in 𝓝 (x:X),∀z:M,y∈(S.d z).full→z=x:=by
  apply Filter.eventually_all.mpr
  intro z
  by_cases t:z=x
  · exact .of_forall fun _ _=>t
  have j:(x:X)∉closure (S.d z).full:=fun l=>t (Subtype.ext (S.unique x.prop l).symm)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds j] with y l e
  exact (l (subset_closure e)).elim

theorem patch (p:M→X→ℂ):∃a:X→ℂ,(∀x:M,a=ᶠ[𝓝 (x:X)] p x)∧
    (∀y:X,a y=0 ∨ ∃x:M,y∈(S.d x).full∧a y=p x y):=by
  let a:=fun y:X=>if l:∃x:M,y∈(S.d x).full then p l.choose y else 0
  refine ⟨a,fun x=>?_,fun y=>?_⟩
  · filter_upwards [(S.c x).open_target.mem_nhds (S.patch x).mem,isolate S x] with y j k
    have l:∃z:M,y∈(S.d z).full:=⟨x,j⟩
    rw [show a y=p l.choose y from dite_eq_left l,k _ l.choose_spec]
  by_cases l:∃z:M,y∈(S.d z).full
  · exact .inr ⟨l.choose,l.choose_spec,dite_eq_left l⟩
  exact .inl (dite_eq_right l)

theorem pathConnected (x:X):IsPathConnected (S.d x).full:=by
  rw [PureMeridian.Disk.full,←(S.c x).image_source_eq_target]
  have h:Convex ℝ (S.c x).source:=by rw [(S.d x).source];exact convex_ball _ _
  exact (h.isPathConnected ⟨_,(S.d x).src⟩).image' (S.c x).continuousOn

include S in
theorem normalize (h:diff f=0):∃a:X→ℂ,(∀x∈M,a x=0)∧Vanish M (f-delta a)∧(Integral f→Integral (f-delta a)):=by
  choose p k using fun x:M=>S.ordinary x (ClosedIn.global h _)
  obtain ⟨a,b,c⟩:=patch S (fun x y=>p x y - p x x)
  refine ⟨a,fun x e=>((b ⟨x,e⟩).eq_of_nhds).trans (sub_self _),?_,fun hf=>?_⟩
  · intro z hz
    let x:M:=⟨z,hz⟩
    refine ⟨_,inter_mem ((S.c z).open_target.mem_nhds (S.patch z).mem) (b x),fun σ u=>?_⟩
    have l (j):a (atV σ j)=p x (atV σ j)-p x x:=(u (.single j)).2
    rw [Pi.sub_apply,k x σ (fun j=>(u j).1),delta,delta,l,l,sub_sub_sub_cancel_right,sub_self,Pi.zero_apply]
  have v (y:X):IntVal (a y):=by
    rcases c y with l|⟨x,r,j⟩
    · exact ⟨0,Int.cast_zero.trans l.symm⟩
    obtain ⟨σ,t,d,e⟩:=path ((pathConnected S x).joinedIn _ (S.patch x).mem y r)
    have m:IntVal (f σ):=hf σ
    rwa [k x σ t,delta,d,e,←j] at m
  exact fun σ=>IntVal.sub (hf σ) ((v _).sub (v _))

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

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

include S in
theorem prepared {v:Rel (M:Set X)}(h:R f v):
    ∃q,R q v∧Vanish M q∧(Integral f→Integral q):=by
  obtain ⟨a,p,k,l⟩:=normalize S h.closed
  exact ⟨_,by simpa only [sub_zero] using h.sub (exact_rel.mpr ⟨a,p,rfl⟩),k,l⟩

include S in
theorem curve [T1Space X]:Pairing (M:Set X) where
  closed:=M.finite_toSet.isClosed
  paths x _:=PureDisk.paths (A.chart x) (A.center x)
  local_ v:=by
    obtain ⟨f,k⟩:=DeligneRelativeCup.exists_rep v
    obtain ⟨q,j,l,_⟩:=prepared S k
    exact ⟨q,j,l⟩

structure Claims :Prop where
  surfaces:∀{X:TopCat.{0}}[T1Space X]{A:Atlas X}{M:Finset X}(_S:System A M),Pairing (M:Set X)
  unique:∀{X:TopCat.{0}}{D:Set X}(C:Pairing D)(u:Rel D)(v:Open D)(t:V X 2),Joint u v t ↔ C.cup u v=t
  compact:∀{X:TopCat.{0}}{D:Set X}(C:Pairing D)(u:Rel D)(v:V X 1),
    C.cup u (cut Dᶜ 1 v)=PureCup.cup X (DeligneRelativeCup.strip D 1 u) v
  functorial:∀{X Y:TopCat.{0}}{D:Set X}{E:Set Y}(a:pair E⟶pair D)(p:C(Part Eᶜ,Part Dᶜ)),
    Square a p→∀u v t,Joint u v t→Joint (RelativeBetti.pull 1 a u) (map p 1 v) (map (compactMap a) 2 t)

theorem verified :Claims where
  surfaces S:=curve S
  unique C _ _ _:=C.computes
  compact:=@Pairing.absolute
  functorial a p l _ _ _ k:=k.pull a p l

end SharpPeriods.PureLink
