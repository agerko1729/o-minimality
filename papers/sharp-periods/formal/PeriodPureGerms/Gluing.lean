module

public import PeriodPureGerms.Primitives

@[expose] public section

/-! # Singular cocycles from compatible germs of primitives -/

noncomputable section
open Set CategoryTheory Filter
open scoped Classical Topology
namespace SharpPeriods.PureGerms
open Cycles.Chains Cycles.Transport PureCup PureDisk PureLocal
variable {X Y:TopCat.{0}} {I:Type} {U:Set X} {f g:Raw X 1} {a b:X→ℂ}

def Coherent (a:X→X→ℂ):=∀x,∀ᶠy in 𝓝 x,Same y (a x) (a y)

theorem coherent (p:∀x:X,PurePotential.BasisAt x) {a:X→X→ℂ} (h:∀x,Near f x (a x)):Coherent a:=
  fun x=>(h x).continue.mono fun y t=>t.same (h y) (p y)

theorem glue {a:X→X→ℂ}(ha:Coherent a):∃!f:Raw X 1,diff f=0 ∧ ∀x,Near f x (a x):=by
  let U:=fun x:X=>interior {y|Same y (a x) (a y)}
  have child (x y:X)(h:y∈U x):Same y (a x) (a y):=by
    have k:=interior_subset (show y∈interior {z|Same z (a x) (a z)} from h)
    exact k
  have mem (x):x∈U x:=mem_interior_iff_mem_nhds.mpr (ha x)
  let C:Cover X X:=⟨U,fun _=>isOpen_interior,fun x=>⟨x,mem x⟩⟩
  let v:Raw X 1:=fun σ=>if h:∃i,σ∈within (U i) 1 then delta (a h.choose) σ else 0
  have k (i):Pulls v (a i) (U i):=by
    intro σ hi
    have h:∃j,σ∈within (U j) 1:=⟨i,hi⟩
    rw [show v σ=delta (a h.choose) σ from dite_eq_left h]
    apply sub_eq_sub_iff_sub_eq_sub.mpr
    apply along (f:=fun x=>a h.choose x-a i x) σ
    intro z
    have t:Same (σ z) (a i) (a (σ z)):=child i _ (hi z)
    exact Same.trans (child h.choose _ (h.choose_spec z)) t.symm
  have t:Closed C v:=by
    intro σ h
    obtain ⟨i,hi⟩:=inside C h
    have e:diff v σ=diff (delta (a i)) σ:=by
      unfold diff
      exact Finset.sum_congr rfl fun j _=>congrArg _ (k i _ (face_in hi j))
    rw [e,(coboundary _).closed];rfl
  obtain ⟨f,h,l⟩:=complete C t
  have b (i):Near f i (a i):=⟨_,isOpen_interior.mem_nhds (mem i),fun σ u=>(l σ (Or.inl ⟨i,u⟩)).trans (k i σ u)⟩
  exact ⟨f,⟨h,b⟩,fun _ ⟨d,s⟩=>coincide d h fun x=>(s x).agree (b x)⟩

theorem boundary {u:V X 1} (h:Reads f u):u=0 ↔∃a:X→ℂ,f=delta a:=by
  constructor
  · intro v
    obtain ⟨g,rfl⟩:=(exact_iff f).mp (v ▸ h)
    let a:=fun x:X=>g (ContinuousMap.const _ x)
    refine ⟨a,?_⟩
    rw [change_diff]
    congr 1
    funext σ
    exact congrArg g (point σ).symm
  rintro ⟨a,rfl⟩
  exact unique h (coboundary a)

end SharpPeriods.PureGerms
